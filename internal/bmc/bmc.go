package bmc

import (
	"fmt"
	"slices"
	"strings"

	"noether/internal/sat"
	"noether/internal/sat/rup"
)

// System models a finite-state Boolean transition system for BMC and k-induction.
// Init references StateVars directly via sat.BVar{Name: v}. Trans and Safe receive
// step-indexed variable maps keyed by the logical names in StateVars.
type System struct {
	Name      string
	StateVars []string
	Init      sat.BoolExpr
	Trans     func(curr, next map[string]sat.BoolExpr) sat.BoolExpr
	Safe      func(s map[string]sat.BoolExpr) sat.BoolExpr
}

// ProofArtifact stores a SAT CNF together with its independently RUP-verified UNSAT trace.
type ProofArtifact struct {
	CNF      sat.CNF
	RUPTrace []rup.Clause
	Verified bool
}

// CheckResult holds the verified outcome of a bounded model checking or k-induction run.
type CheckResult struct {
	Status      string            // "PROVED" | "REFUTED" | "BOUNDED" | "UNKNOWN"
	Mode        string            // "bmc" | "k_induction"
	Bound       int               // unrolling / induction depth k
	Trace       []map[string]bool // concrete counterexample trace when Status == "REFUTED"
	FailingStep int               // earliest step t in Trace where Safe(s_t) is false (-1 if none)
	NumVars     int               // variable count of the decisive CNF
	NumClauses  int               // clause count of the decisive CNF
	RUPModel    []bool            // SAT witness model when REFUTED (verified via rup.VerifyModel)
	RUPTrace    []rup.Clause      // RUP UNSAT trace for decisive formula (verified via rup.VerifyUNSAT)
	BaseProof   *ProofArtifact    // verified base-case UNSAT proof
	StepProof   *ProofArtifact    // verified inductive-step UNSAT proof (when step is UNSAT)
	Reason      string            // concise explanation of the epistemic status
}

// Check performs bounded model checking up to depth k:
//
//	Init(s_0) ∧ ⋀_{t<k} Trans(s_t, s_{t+1}) ∧ ⋁_{t<=k} ¬Safe(s_t)
//
// SAT yields a verified counterexample trace with Status "REFUTED".
// UNSAT yields a RUP-verified proof with Status "BOUNDED" (never "PROVED").
func Check(sys System, k int) (*CheckResult, error) {
	return CheckWithBudget(sys, k, 0, 0)
}

// CheckWithBudget is like Check with optional CDCL conflict/decision budgets (<=0 means unlimited).
func CheckWithBudget(sys System, k int, maxConflicts, maxDecisions int64) (*CheckResult, error) {
	if err := validateSystem(sys, k); err != nil {
		return nil, err
	}

	stepNames, stepExprs := allocSteps(sys.StateVars, k+1)

	initExpr, err := substBoolExpr(sys.Init, stepExprs[0], sys.StateVars)
	if err != nil {
		return nil, fmt.Errorf("bmc: init: %w", err)
	}

	conjs := make([]sat.BoolExpr, 0, k+2)
	conjs = append(conjs, initExpr)

	for t := 0; t < k; t++ {
		tr := sys.Trans(stepExprs[t], stepExprs[t+1])
		if tr == nil {
			return nil, fmt.Errorf("bmc: trans returned nil at step %d", t)
		}
		conjs = append(conjs, tr)
	}

	badDisjs := make([]sat.BoolExpr, 0, k+1)
	for t := 0; t <= k; t++ {
		sf := sys.Safe(stepExprs[t])
		if sf == nil {
			return nil, fmt.Errorf("bmc: safe returned nil at step %d", t)
		}
		badDisjs = append(badDisjs, sat.BNot{X: sf})
	}
	conjs = append(conjs, buildOr(badDisjs))

	formula := buildAnd(conjs)
	cnf, varMap := sat.EncodeTseitin(formula)
	res := sat.SolveWithBudget(cnf, true, maxConflicts, maxDecisions)

	switch res.Status {
	case "SAT":
		if err := rup.VerifyModel(cnf.NumVars, cnf.Clauses, res.Model); err != nil {
			return nil, fmt.Errorf("bmc: SAT model verification failed: %w", err)
		}
		trace := extractTrace(sys.StateVars, stepNames, varMap, res.Model)
		failStep, err := verifyCounterexampleTrace(sys, trace)
		if err != nil {
			return nil, fmt.Errorf("bmc: counterexample trace validation failed: %w", err)
		}
		return &CheckResult{
			Status:      "REFUTED",
			Mode:        "bmc",
			Bound:       k,
			Trace:       trace,
			FailingStep: failStep,
			NumVars:     cnf.NumVars,
			NumClauses:  len(cnf.Clauses),
			RUPModel:    slices.Clone(res.Model),
			Reason:      fmt.Sprintf("safety violated at step %d within bound k=%d (model RUP-verified)", failStep, k),
		}, nil

	case "UNSAT":
		if err := rup.VerifyUNSAT(cnf.NumVars, cnf.Clauses, res.RUPTrace); err != nil {
			return nil, fmt.Errorf("bmc: UNSAT RUP verification failed: %w", err)
		}
		art := &ProofArtifact{
			CNF:      cnf,
			RUPTrace: slices.Clone(res.RUPTrace),
			Verified: true,
		}
		return &CheckResult{
			Status:      "BOUNDED",
			Mode:        "bmc",
			Bound:       k,
			FailingStep: -1,
			NumVars:     cnf.NumVars,
			NumClauses:  len(cnf.Clauses),
			RUPTrace:    slices.Clone(res.RUPTrace),
			BaseProof:   art,
			Reason:      fmt.Sprintf("no safety violation within k=%d steps (RUP-verified; unbounded safety not yet proved)", k),
		}, nil

	default:
		return &CheckResult{
			Status:      "UNKNOWN",
			Mode:        "bmc",
			Bound:       k,
			FailingStep: -1,
			NumVars:     cnf.NumVars,
			NumClauses:  len(cnf.Clauses),
			Reason:      fmt.Sprintf("SAT solver returned UNKNOWN at bound k=%d", k),
		}, nil
	}
}

// CheckKInduction runs k-induction on sys at depth k:
//
//  1. Base case: Check(sys, k). If REFUTED or UNKNOWN, return immediately.
//  2. Inductive step:
//     ⋀_{t<k} (Safe(s_t) ∧ Trans(s_t, s_{t+1})) ∧ ¬Safe(s_k)
//     If UNSAT (and RUP-verified), upgrade honestly to Status "PROVED".
//     Otherwise remain Status "BOUNDED" (an inductive counterexample may be unreachable).
func CheckKInduction(sys System, k int) (*CheckResult, error) {
	return CheckKInductionWithBudget(sys, k, 0, 0)
}

// CheckKInductionWithBudget is like CheckKInduction with optional CDCL conflict/decision budgets.
func CheckKInductionWithBudget(sys System, k int, maxConflicts, maxDecisions int64) (*CheckResult, error) {
	base, err := CheckWithBudget(sys, k, maxConflicts, maxDecisions)
	if err != nil {
		return nil, err
	}
	base.Mode = "k_induction"
	if base.Status != "BOUNDED" {
		return base, nil
	}

	_, stepExprs := allocSteps(sys.StateVars, k+1)

	conjs := make([]sat.BoolExpr, 0, 2*k+1)
	for t := 0; t < k; t++ {
		sf := sys.Safe(stepExprs[t])
		if sf == nil {
			return nil, fmt.Errorf("bmc: safe returned nil at inductive step %d", t)
		}
		tr := sys.Trans(stepExprs[t], stepExprs[t+1])
		if tr == nil {
			return nil, fmt.Errorf("bmc: trans returned nil at inductive step %d", t)
		}
		conjs = append(conjs, sf, tr)
	}
	lastSafe := sys.Safe(stepExprs[k])
	if lastSafe == nil {
		return nil, fmt.Errorf("bmc: safe returned nil at inductive step %d", k)
	}
	conjs = append(conjs, sat.BNot{X: lastSafe})

	stepFormula := buildAnd(conjs)
	stepCNF, _ := sat.EncodeTseitin(stepFormula)
	stepRes := sat.SolveWithBudget(stepCNF, true, maxConflicts, maxDecisions)

	switch stepRes.Status {
	case "UNSAT":
		if err := rup.VerifyUNSAT(stepCNF.NumVars, stepCNF.Clauses, stepRes.RUPTrace); err != nil {
			return nil, fmt.Errorf("bmc: inductive step RUP verification failed: %w", err)
		}
		stepArt := &ProofArtifact{
			CNF:      stepCNF,
			RUPTrace: slices.Clone(stepRes.RUPTrace),
			Verified: true,
		}
		if base.BaseProof == nil || !base.BaseProof.Verified {
			return nil, fmt.Errorf("bmc: refusing PROVED status without verified base-case proof")
		}
		return &CheckResult{
			Status:      "PROVED",
			Mode:        "k_induction",
			Bound:       k,
			FailingStep: -1,
			NumVars:     stepCNF.NumVars,
			NumClauses:  len(stepCNF.Clauses),
			RUPTrace:    slices.Clone(stepRes.RUPTrace),
			BaseProof:   base.BaseProof,
			StepProof:   stepArt,
			Reason:      fmt.Sprintf("base case (0..%d) and %d-inductive step both UNSAT (RUP-verified)", k, k),
		}, nil

	case "SAT":
		if err := rup.VerifyModel(stepCNF.NumVars, stepCNF.Clauses, stepRes.Model); err != nil {
			return nil, fmt.Errorf("bmc: inductive step model verification failed: %w", err)
		}
		base.Reason = fmt.Sprintf("base case holds through k=%d (RUP-verified), but %d-inductive step is SAT (may be spurious/unreachable)", k, k)
		return base, nil

	default:
		base.Status = "UNKNOWN"
		base.Reason = fmt.Sprintf("base case holds through k=%d, but %d-inductive step returned UNKNOWN", k, k)
		return base, nil
	}
}

// MutexBuggy returns a 2-process mutual exclusion model with a classic check-then-act
// race: each process checks the other process's critical-section flag in the current
// state rather than enforcing mutual exclusion or turn ownership.
// Safety holds at k=0 and is refuted at every k>=1.
func MutexBuggy() System {
	return System{
		Name:      "mutex_buggy",
		StateVars: []string{"cs0", "cs1"},
		Init:      And(sat.BNot{X: sat.BVar{Name: "cs0"}}, sat.BNot{X: sat.BVar{Name: "cs1"}}),
		Trans: func(curr, next map[string]sat.BoolExpr) sat.BoolExpr {
			// P0 may stay in CS, or enter if it observes P1 outside CS in curr.
			p0Guard := sat.BImp{
				L: next["cs0"],
				R: sat.BOr{L: curr["cs0"], R: sat.BNot{X: curr["cs1"]}},
			}
			// P1 may stay in CS, or enter if it observes P0 outside CS in curr.
			p1Guard := sat.BImp{
				L: next["cs1"],
				R: sat.BOr{L: curr["cs1"], R: sat.BNot{X: curr["cs0"]}},
			}
			return And(p0Guard, p1Guard)
		},
		Safe: func(s map[string]sat.BoolExpr) sat.BoolExpr {
			return sat.BNot{X: sat.BAnd{L: s["cs0"], R: s["cs1"]}}
		},
	}
}

// MutexFixed returns a 2-process mutual exclusion model guarded by a strictly
// alternating turn token. Plain BMC returns BOUNDED for any k; 1-induction (k=1)
// proves mutual exclusion for all reachable steps.
func MutexFixed() System {
	return System{
		Name:      "mutex_fixed",
		StateVars: []string{"cs0", "cs1", "turn"},
		Init: And(
			sat.BNot{X: sat.BVar{Name: "cs0"}},
			sat.BNot{X: sat.BVar{Name: "cs1"}},
			sat.BNot{X: sat.BVar{Name: "turn"}},
		),
		Trans: func(curr, next map[string]sat.BoolExpr) sat.BoolExpr {
			// P0 may hold CS in next only when turn is false; P1 only when turn is true.
			p0Guard := sat.BImp{L: next["cs0"], R: sat.BNot{X: curr["turn"]}}
			p1Guard := sat.BImp{L: next["cs1"], R: curr["turn"]}
			turnStep := sat.BIff{L: next["turn"], R: sat.BNot{X: curr["turn"]}}
			return And(p0Guard, p1Guard, turnStep)
		},
		Safe: func(s map[string]sat.BoolExpr) sat.BoolExpr {
			return sat.BNot{X: sat.BAnd{L: s["cs0"], R: s["cs1"]}}
		},
	}
}

// And constructs a conjunction of Boolean expressions (true for empty slice).
func And(exprs ...sat.BoolExpr) sat.BoolExpr {
	return buildAnd(exprs)
}

// Or constructs a disjunction of Boolean expressions (false for empty slice).
func Or(exprs ...sat.BoolExpr) sat.BoolExpr {
	return buildOr(exprs)
}

// EvalBoolExpr evaluates a sat.BoolExpr under a concrete Boolean variable assignment.
func EvalBoolExpr(e sat.BoolExpr, env map[string]bool) (bool, error) {
	switch n := e.(type) {
	case sat.BVar:
		v, ok := env[n.Name]
		if !ok {
			return false, fmt.Errorf("unbound boolean variable %q", n.Name)
		}
		return v, nil
	case sat.BConst:
		return n.Val, nil
	case sat.BNot:
		x, err := EvalBoolExpr(n.X, env)
		return !x, err
	case sat.BAnd:
		l, err := EvalBoolExpr(n.L, env)
		if err != nil {
			return false, err
		}
		r, err := EvalBoolExpr(n.R, env)
		return l && r, err
	case sat.BOr:
		l, err := EvalBoolExpr(n.L, env)
		if err != nil {
			return false, err
		}
		r, err := EvalBoolExpr(n.R, env)
		return l || r, err
	case sat.BImp:
		l, err := EvalBoolExpr(n.L, env)
		if err != nil {
			return false, err
		}
		r, err := EvalBoolExpr(n.R, env)
		return !l || r, err
	case sat.BIff:
		l, err := EvalBoolExpr(n.L, env)
		if err != nil {
			return false, err
		}
		r, err := EvalBoolExpr(n.R, env)
		return l == r, err
	case sat.BXor:
		l, err := EvalBoolExpr(n.L, env)
		if err != nil {
			return false, err
		}
		r, err := EvalBoolExpr(n.R, env)
		return l != r, err
	default:
		return false, fmt.Errorf("unknown BoolExpr node %T", e)
	}
}

// FormatTrace renders a counterexample trace as a readable multi-line string.
func FormatTrace(vars []string, trace []map[string]bool) string {
	var sb strings.Builder
	for t, state := range trace {
		fmt.Fprintf(&sb, "s%d: {", t)
		for i, v := range vars {
			if i > 0 {
				sb.WriteString(", ")
			}
			fmt.Fprintf(&sb, "%s=%t", v, state[v])
		}
		sb.WriteByte('}')
		if t+1 < len(trace) {
			sb.WriteByte('\n')
		}
	}
	return sb.String()
}

func validateSystem(sys System, k int) error {
	if k < 0 {
		return fmt.Errorf("bmc: bound k must be >= 0, got %d", k)
	}
	if len(sys.StateVars) == 0 {
		return fmt.Errorf("bmc: system %q must declare at least one state variable", sys.Name)
	}
	seen := make(map[string]bool, len(sys.StateVars))
	for _, v := range sys.StateVars {
		if v == "" {
			return fmt.Errorf("bmc: system %q contains empty state variable name", sys.Name)
		}
		if seen[v] {
			return fmt.Errorf("bmc: system %q contains duplicate state variable %q", sys.Name, v)
		}
		seen[v] = true
	}
	if sys.Init == nil {
		return fmt.Errorf("bmc: system %q has nil Init", sys.Name)
	}
	if sys.Trans == nil {
		return fmt.Errorf("bmc: system %q has nil Trans", sys.Name)
	}
	if sys.Safe == nil {
		return fmt.Errorf("bmc: system %q has nil Safe", sys.Name)
	}
	return nil
}

func allocSteps(vars []string, numSteps int) ([]map[string]string, []map[string]sat.BoolExpr) {
	names := make([]map[string]string, numSteps)
	exprs := make([]map[string]sat.BoolExpr, numSteps)
	for t := 0; t < numSteps; t++ {
		nm := make(map[string]string, len(vars))
		ex := make(map[string]sat.BoolExpr, len(vars))
		for idx, v := range vars {
			encoded := fmt.Sprintf("bmc_t%d_v%d_%s", t, idx, v)
			nm[v] = encoded
			ex[v] = sat.BVar{Name: encoded}
		}
		names[t] = nm
		exprs[t] = ex
	}
	return names, exprs
}

func substBoolExpr(e sat.BoolExpr, mapping map[string]sat.BoolExpr, allowed []string) (sat.BoolExpr, error) {
	switch n := e.(type) {
	case sat.BVar:
		rep, ok := mapping[n.Name]
		if !ok {
			return nil, fmt.Errorf("variable %q is not in StateVars %v", n.Name, allowed)
		}
		return rep, nil
	case sat.BConst:
		return n, nil
	case sat.BNot:
		x, err := substBoolExpr(n.X, mapping, allowed)
		return sat.BNot{X: x}, err
	case sat.BAnd:
		l, err := substBoolExpr(n.L, mapping, allowed)
		if err != nil {
			return nil, err
		}
		r, err := substBoolExpr(n.R, mapping, allowed)
		return sat.BAnd{L: l, R: r}, err
	case sat.BOr:
		l, err := substBoolExpr(n.L, mapping, allowed)
		if err != nil {
			return nil, err
		}
		r, err := substBoolExpr(n.R, mapping, allowed)
		return sat.BOr{L: l, R: r}, err
	case sat.BImp:
		l, err := substBoolExpr(n.L, mapping, allowed)
		if err != nil {
			return nil, err
		}
		r, err := substBoolExpr(n.R, mapping, allowed)
		return sat.BImp{L: l, R: r}, err
	case sat.BIff:
		l, err := substBoolExpr(n.L, mapping, allowed)
		if err != nil {
			return nil, err
		}
		r, err := substBoolExpr(n.R, mapping, allowed)
		return sat.BIff{L: l, R: r}, err
	case sat.BXor:
		l, err := substBoolExpr(n.L, mapping, allowed)
		if err != nil {
			return nil, err
		}
		r, err := substBoolExpr(n.R, mapping, allowed)
		return sat.BXor{L: l, R: r}, err
	default:
		return nil, fmt.Errorf("unknown BoolExpr node %T", e)
	}
}

func extractTrace(vars []string, stepNames []map[string]string, varMap map[string]int, model []bool) []map[string]bool {
	trace := make([]map[string]bool, len(stepNames))
	for t, nm := range stepNames {
		state := make(map[string]bool, len(vars))
		for _, v := range vars {
			if idx, ok := varMap[nm[v]]; ok && idx >= 0 && idx < len(model) {
				state[v] = model[idx]
			}
		}
		trace[t] = state
	}
	return trace
}

// verifyCounterexampleTrace independently checks Init(s_0), Trans(s_t, s_{t+1}),
// and finds the earliest step where Safe(s_t) evaluates to false.
func verifyCounterexampleTrace(sys System, trace []map[string]bool) (int, error) {
	if len(trace) == 0 {
		return -1, fmt.Errorf("empty trace")
	}
	initOK, err := EvalBoolExpr(sys.Init, trace[0])
	if err != nil {
		return -1, fmt.Errorf("eval Init: %w", err)
	}
	if !initOK {
		return -1, fmt.Errorf("trace[0] does not satisfy Init")
	}
	for t := 0; t+1 < len(trace); t++ {
		env := make(map[string]bool, 2*len(sys.StateVars))
		curr := make(map[string]sat.BoolExpr, len(sys.StateVars))
		next := make(map[string]sat.BoolExpr, len(sys.StateVars))
		for idx, v := range sys.StateVars {
			cn := fmt.Sprintf("curr_%d_%s", idx, v)
			nn := fmt.Sprintf("next_%d_%s", idx, v)
			curr[v] = sat.BVar{Name: cn}
			next[v] = sat.BVar{Name: nn}
			env[cn] = trace[t][v]
			env[nn] = trace[t+1][v]
		}
		trOK, err := EvalBoolExpr(sys.Trans(curr, next), env)
		if err != nil {
			return -1, fmt.Errorf("eval Trans at step %d: %w", t, err)
		}
		if !trOK {
			return -1, fmt.Errorf("trace[%d]->trace[%d] violates Trans", t, t+1)
		}
	}

	failStep := -1
	for t, st := range trace {
		sExpr := make(map[string]sat.BoolExpr, len(sys.StateVars))
		for _, v := range sys.StateVars {
			sExpr[v] = sat.BVar{Name: v}
		}
		safeOK, err := EvalBoolExpr(sys.Safe(sExpr), st)
		if err != nil {
			return -1, fmt.Errorf("eval Safe at step %d: %w", t, err)
		}
		if !safeOK {
			failStep = t
			break
		}
	}
	if failStep < 0 {
		return -1, fmt.Errorf("trace satisfies Safe at every step")
	}
	return failStep, nil
}

func buildAnd(exprs []sat.BoolExpr) sat.BoolExpr {
	if len(exprs) == 0 {
		return sat.BConst{Val: true}
	}
	acc := exprs[0]
	for i := 1; i < len(exprs); i++ {
		acc = sat.BAnd{L: acc, R: exprs[i]}
	}
	return acc
}

func buildOr(exprs []sat.BoolExpr) sat.BoolExpr {
	if len(exprs) == 0 {
		return sat.BConst{Val: false}
	}
	acc := exprs[0]
	for i := 1; i < len(exprs); i++ {
		acc = sat.BOr{L: acc, R: exprs[i]}
	}
	return acc
}
