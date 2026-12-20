package bmc

import (
	"fmt"
	"math/big"
	"slices"
	"strconv"
	"strings"

	"noether/internal/sat"
	"noether/internal/sat/rup"
)

const (
	defaultMaxCEGISIterations = 1024
	defaultMaxDomainChecks    = 1_000_000
	maxBoolExhaustiveVars     = 20
)

// SynthSpec specifies a Counterexample-Guided Inductive Synthesis (CEGIS-lite) task.
// Exactly one of Linear or Bool must be non-nil.
type SynthSpec struct {
	Name   string
	Linear *LinearSpec
	Bool   *BoolSpec
}

// LinearSpec synthesizes integer parameters params = [w_0, ..., w_{m-1}, b] for a linear
// template f(x) = sum_i w_i * x_i + b over integer inputs x_0, ..., x_{m-1}.
type LinearSpec struct {
	InputVars  []string
	ParamNames []string // optional labels for [w_0..w_{m-1}, b]
	ParamMin   int64
	ParamMax   int64
	InputMin   int64
	InputMax   int64

	// Check returns true iff params satisfy the specification on inputs.
	Check func(params []int64, inputs []int64) bool

	// SymbolicVerify optionally verifies a candidate parameter vector symbolically
	// (e.g., via an SMT/LIA solver). Returning ("PROVED", nil, nil) upgrades the verdict
	// to "PROVED". Returning ("REFUTED", cex, nil) feeds cex back into the CEGIS loop.
	SymbolicVerify func(params []int64) (status string, counterexample []int64, err error)

	// DomainIsExact indicates that [InputMin, InputMax]^len(InputVars) is the complete
	// intended specification domain. When false and SymbolicVerify does not prove the
	// candidate, exhaustive checking over the box only earns Status "BOUNDED".
	DomainIsExact bool

	SeedInputs     [][]int64
	MaxIterations  int
	MaxDomainCheck int
}

// BoolSpec synthesizes Boolean parameters for a parameterized sat.BoolExpr template.
// When Target is provided, candidate verification and counterexample extraction are
// performed via SAT with RUP-verified proofs for both "PROVED" and "REFUTED".
type BoolSpec struct {
	InputVars     []string
	ParamVars     []string
	Template      func(params, inputs map[string]sat.BoolExpr) sat.BoolExpr
	Target        sat.BoolExpr
	Oracle        func(inputs map[string]bool) bool
	MaxIterations int
}

// SynthResult holds the outcome of a CEGIS-lite synthesis run.
type SynthResult struct {
	Status          string              // "PROVED" | "REFUTED" | "BOUNDED" | "UNKNOWN"
	Mode            string              // "linear_cegis" | "bool_cegis"
	Candidate       string              // human-readable synthesized candidate description
	Params          []int64             // synthesized integer parameters (linear mode)
	ParamMap        map[string]bool     // synthesized boolean parameters (bool mode)
	Iterations      int                 // number of CEGIS synthesize-verify rounds executed
	Counterexamples []map[string]string // formatted counterexamples discovered during synthesis
	LinearCexs      [][]int64           // raw integer counterexamples (linear mode)
	BoolCexs        []map[string]bool   // raw boolean counterexamples (bool mode)
	RUPTrace        []rup.Clause        // RUP proof trace (bool mode, when PROVED or REFUTED)
	Proof           *ProofArtifact      // self-contained CNF + verified RUP proof (bool mode)
	Reason          string
}

// LinearEval computes sum_{i=0}^{m-1} params[i]*inputs[i] + params[m] using exact big.Int arithmetic.
func LinearEval(params []int64, inputs []int64) (*big.Int, error) {
	if len(params) != len(inputs)+1 {
		return nil, fmt.Errorf("bmc: LinearEval expects %d params for %d inputs, got %d", len(inputs)+1, len(inputs), len(params))
	}
	acc := big.NewInt(params[len(inputs)])
	term := new(big.Int)
	for i, x := range inputs {
		term.Mul(big.NewInt(params[i]), big.NewInt(x))
		acc.Add(acc, term)
	}
	return acc, nil
}

// FormatLinearExpr renders params = [w_0..w_{m-1}, b] over inputVars as an algebraic string.
func FormatLinearExpr(params []int64, inputVars []string) string {
	var parts []string
	for i, v := range inputVars {
		if i >= len(params) {
			break
		}
		w := params[i]
		if w == 0 {
			continue
		}
		switch {
		case len(parts) == 0 && w == 1:
			parts = append(parts, v)
		case len(parts) == 0 && w == -1:
			parts = append(parts, "-"+v)
		case len(parts) == 0:
			parts = append(parts, fmt.Sprintf("%d*%s", w, v))
		case w == 1:
			parts = append(parts, "+ "+v)
		case w == -1:
			parts = append(parts, "- "+v)
		case w > 0:
			parts = append(parts, fmt.Sprintf("+ %d*%s", w, v))
		default:
			parts = append(parts, fmt.Sprintf("- %d*%s", -w, v))
		}
	}
	if len(params) > len(inputVars) {
		b := params[len(inputVars)]
		switch {
		case len(parts) == 0:
			return strconv.FormatInt(b, 10)
		case b > 0:
			parts = append(parts, fmt.Sprintf("+ %d", b))
		case b < 0:
			parts = append(parts, fmt.Sprintf("- %d", -b))
		}
	}
	if len(parts) == 0 {
		return "0"
	}
	return strings.Join(parts, " ")
}

// Synthesize runs a CEGIS-lite counterexample-guided synthesis loop for either a small-integer
// linear parameter grammar or a finite Boolean template grammar.
func Synthesize(spec SynthSpec) (*SynthResult, error) {
	if (spec.Linear == nil) == (spec.Bool == nil) {
		return nil, fmt.Errorf("bmc: SynthSpec %q must specify exactly one of Linear or Bool", spec.Name)
	}
	if spec.Linear != nil {
		return synthesizeLinear(*spec.Linear)
	}
	return synthesizeBool(*spec.Bool)
}

func synthesizeLinear(spec LinearSpec) (*SynthResult, error) {
	if len(spec.InputVars) == 0 {
		return nil, fmt.Errorf("bmc: linear spec requires at least one input variable")
	}
	if spec.Check == nil {
		return nil, fmt.Errorf("bmc: linear spec requires a Check function")
	}
	if spec.ParamMin > spec.ParamMax {
		return nil, fmt.Errorf("bmc: invalid param bounds [%d, %d]", spec.ParamMin, spec.ParamMax)
	}
	if spec.InputMin > spec.InputMax {
		return nil, fmt.Errorf("bmc: invalid input bounds [%d, %d]", spec.InputMin, spec.InputMax)
	}

	maxIter := spec.MaxIterations
	if maxIter <= 0 {
		maxIter = defaultMaxCEGISIterations
	}
	maxDomain := spec.MaxDomainCheck
	if maxDomain <= 0 {
		maxDomain = defaultMaxDomainChecks
	}

	numParams := len(spec.InputVars) + 1
	cexs := make([][]int64, 0, len(spec.SeedInputs))
	cexKeys := make(map[string]bool, len(spec.SeedInputs))
	addCex := func(in []int64) bool {
		key := formatIntVecKey(in)
		if cexKeys[key] {
			return false
		}
		cexKeys[key] = true
		cexs = append(cexs, slices.Clone(in))
		return true
	}
	for _, seed := range spec.SeedInputs {
		if len(seed) != len(spec.InputVars) {
			return nil, fmt.Errorf("bmc: seed input length %d != %d", len(seed), len(spec.InputVars))
		}
		addCex(seed)
	}

	formatAllCexs := func() []map[string]string {
		out := make([]map[string]string, len(cexs))
		for i, c := range cexs {
			m := make(map[string]string, len(spec.InputVars))
			for j, v := range spec.InputVars {
				m[v] = strconv.FormatInt(c[j], 10)
			}
			out[i] = m
		}
		return out
	}

	for iter := 1; iter <= maxIter; iter++ {
		params, found := findLinearCandidate(numParams, spec.ParamMin, spec.ParamMax, cexs, spec.Check)
		if !found {
			return &SynthResult{
				Status:          "REFUTED",
				Mode:            "linear_cegis",
				Iterations:      iter,
				Counterexamples: formatAllCexs(),
				LinearCexs:      cexs,
				Reason:          fmt.Sprintf("no parameter vector in [%d,%d]^%d satisfies all %d counterexample(s)", spec.ParamMin, spec.ParamMax, numParams, len(cexs)),
			}, nil
		}

		candStr := FormatLinearExpr(params, spec.InputVars)

		// Optional symbolic/SMT verification hook.
		symbolicInconclusive := false
		if spec.SymbolicVerify != nil {
			symStatus, symCex, err := spec.SymbolicVerify(slices.Clone(params))
			if err != nil {
				return nil, fmt.Errorf("bmc: symbolic verify failed: %w", err)
			}
			switch symStatus {
			case "PROVED":
				return &SynthResult{
					Status:          "PROVED",
					Mode:            "linear_cegis",
					Candidate:       candStr,
					Params:          params,
					Iterations:      iter,
					Counterexamples: formatAllCexs(),
					LinearCexs:      cexs,
					Reason:          "candidate symbolically verified over full specification domain",
				}, nil
			case "REFUTED":
				if len(symCex) == len(spec.InputVars) && addCex(symCex) {
					continue
				}
				return &SynthResult{
					Status:          "UNKNOWN",
					Mode:            "linear_cegis",
					Candidate:       candStr,
					Params:          params,
					Iterations:      iter,
					Counterexamples: formatAllCexs(),
					LinearCexs:      cexs,
					Reason:          "symbolic verifier refuted candidate without supplying a new counterexample",
				}, nil
			default:
				symbolicInconclusive = true
			}
		}

		// Finite-domain verification over [InputMin, InputMax]^len(InputVars).
		cex, exhausted, checkedAll := findLinearCounterexample(len(spec.InputVars), spec.InputMin, spec.InputMax, maxDomain, params, spec.Check)
		if cex != nil {
			if !addCex(cex) {
				return &SynthResult{
					Status:          "UNKNOWN",
					Mode:            "linear_cegis",
					Candidate:       candStr,
					Params:          params,
					Iterations:      iter,
					Counterexamples: formatAllCexs(),
					LinearCexs:      cexs,
					Reason:          "spec Check function behaved inconsistently on repeated counterexample",
				}, nil
			}
			continue
		}

		if exhausted && checkedAll {
			status := "BOUNDED"
			reason := fmt.Sprintf("verified on finite box [%d,%d]^%d only (unbounded domain not proved)", spec.InputMin, spec.InputMax, len(spec.InputVars))
			if spec.DomainIsExact && !symbolicInconclusive {
				status = "PROVED"
				reason = fmt.Sprintf("exhaustively verified over exact finite domain [%d,%d]^%d", spec.InputMin, spec.InputMax, len(spec.InputVars))
			}
			return &SynthResult{
				Status:          status,
				Mode:            "linear_cegis",
				Candidate:       candStr,
				Params:          params,
				Iterations:      iter,
				Counterexamples: formatAllCexs(),
				LinearCexs:      cexs,
				Reason:          reason,
			}, nil
		}

		return &SynthResult{
			Status:          "UNKNOWN",
			Mode:            "linear_cegis",
			Candidate:       candStr,
			Params:          params,
			Iterations:      iter,
			Counterexamples: formatAllCexs(),
			LinearCexs:      cexs,
			Reason:          fmt.Sprintf("finite domain check budget (%d) exhausted without finding a counterexample", maxDomain),
		}, nil
	}

	return &SynthResult{
		Status:          "UNKNOWN",
		Mode:            "linear_cegis",
		Iterations:      maxIter,
		Counterexamples: formatAllCexs(),
		LinearCexs:      cexs,
		Reason:          fmt.Sprintf("CEGIS reached max iterations (%d) without converging", maxIter),
	}, nil
}

func findLinearCandidate(numParams int, pMin, pMax int64, cexs [][]int64, check func([]int64, []int64) bool) ([]int64, bool) {
	cur := make([]int64, numParams)
	var rec func(idx int) ([]int64, bool)
	rec = func(idx int) ([]int64, bool) {
		if idx == numParams {
			for _, cx := range cexs {
				if !check(cur, cx) {
					return nil, false
				}
			}
			return slices.Clone(cur), true
		}
		for v := pMin; v <= pMax; v++ {
			cur[idx] = v
			if sol, ok := rec(idx + 1); ok {
				return sol, true
			}
		}
		return nil, false
	}
	return rec(0)
}

func findLinearCounterexample(numInputs int, inMin, inMax int64, maxChecks int, params []int64, check func([]int64, []int64) bool) (cex []int64, exhausted bool, checkedAll bool) {
	cur := make([]int64, numInputs)
	checked := 0
	var rec func(idx int) ([]int64, bool)
	rec = func(idx int) ([]int64, bool) {
		if idx == numInputs {
			if checked >= maxChecks {
				return nil, false
			}
			checked++
			if !check(params, cur) {
				return slices.Clone(cur), true
			}
			return nil, true
		}
		for v := inMin; v <= inMax; v++ {
			cur[idx] = v
			found, ok := rec(idx + 1)
			if found != nil {
				return found, true
			}
			if !ok {
				return nil, false
			}
		}
		return nil, true
	}
	found, complete := rec(0)
	if found != nil {
		return found, false, false
	}
	return nil, true, complete
}

func formatIntVecKey(xs []int64) string {
	var sb strings.Builder
	for i, x := range xs {
		if i > 0 {
			sb.WriteByte(',')
		}
		sb.WriteString(strconv.FormatInt(x, 10))
	}
	return sb.String()
}

func synthesizeBool(spec BoolSpec) (*SynthResult, error) {
	if len(spec.ParamVars) == 0 {
		return nil, fmt.Errorf("bmc: bool spec requires at least one parameter variable")
	}
	if spec.Template == nil {
		return nil, fmt.Errorf("bmc: bool spec requires a Template function")
	}
	if spec.Target == nil && spec.Oracle == nil {
		return nil, fmt.Errorf("bmc: bool spec requires either Target or Oracle")
	}
	if err := checkUniqueNames(spec.InputVars, "input"); err != nil {
		return nil, err
	}
	if err := checkUniqueNames(spec.ParamVars, "param"); err != nil {
		return nil, err
	}

	maxIter := spec.MaxIterations
	if maxIter <= 0 {
		maxIter = defaultMaxCEGISIterations
	}

	var cexs []map[string]bool
	cexKeys := make(map[string]bool)
	addCex := func(m map[string]bool) bool {
		key := formatBoolMapKey(spec.InputVars, m)
		if cexKeys[key] {
			return false
		}
		cexKeys[key] = true
		cp := make(map[string]bool, len(spec.InputVars))
		for _, v := range spec.InputVars {
			cp[v] = m[v]
		}
		cexs = append(cexs, cp)
		return true
	}

	formatAllCexs := func() []map[string]string {
		out := make([]map[string]string, len(cexs))
		for i, c := range cexs {
			m := make(map[string]string, len(spec.InputVars))
			for _, v := range spec.InputVars {
				m[v] = strconv.FormatBool(c[v])
			}
			out[i] = m
		}
		return out
	}

	paramExprs := make(map[string]sat.BoolExpr, len(spec.ParamVars))
	for i, p := range spec.ParamVars {
		paramExprs[p] = sat.BVar{Name: fmt.Sprintf("cegis_p%d_%s", i, p)}
	}

	for iter := 1; iter <= maxIter; iter++ {
		// 1. Synthesize step: find params consistent with all counterexamples.
		conjs := make([]sat.BoolExpr, 0, len(cexs))
		for _, cx := range cexs {
			inConsts := make(map[string]sat.BoolExpr, len(spec.InputVars))
			for _, v := range spec.InputVars {
				inConsts[v] = sat.BConst{Val: cx[v]}
			}
			var want bool
			if spec.Target != nil {
				var err error
				want, err = EvalBoolExpr(spec.Target, cx)
				if err != nil {
					return nil, fmt.Errorf("bmc: eval target on counterexample: %w", err)
				}
			} else {
				want = spec.Oracle(cx)
			}
			tmpl := spec.Template(paramExprs, inConsts)
			if tmpl == nil {
				return nil, fmt.Errorf("bmc: template returned nil")
			}
			conjs = append(conjs, sat.BIff{L: tmpl, R: sat.BConst{Val: want}})
		}

		synthCNF, synthVarMap := sat.EncodeTseitin(buildAnd(conjs))
		synthRes := sat.Solve(synthCNF, true)

		if synthRes.Status == "UNSAT" {
			if err := rup.VerifyUNSAT(synthCNF.NumVars, synthCNF.Clauses, synthRes.RUPTrace); err != nil {
				return nil, fmt.Errorf("bmc: bool CEGIS infeasibility RUP verification failed: %w", err)
			}
			return &SynthResult{
				Status:          "REFUTED",
				Mode:            "bool_cegis",
				Iterations:      iter,
				Counterexamples: formatAllCexs(),
				BoolCexs:        cexs,
				RUPTrace:        slices.Clone(synthRes.RUPTrace),
				Proof: &ProofArtifact{
					CNF:      synthCNF,
					RUPTrace: slices.Clone(synthRes.RUPTrace),
					Verified: true,
				},
				Reason: fmt.Sprintf("no parameter assignment matches the %d counterexample(s) (RUP-verified)", len(cexs)),
			}, nil
		}
		if synthRes.Status != "SAT" {
			return &SynthResult{
				Status:          "UNKNOWN",
				Mode:            "bool_cegis",
				Iterations:      iter,
				Counterexamples: formatAllCexs(),
				BoolCexs:        cexs,
				Reason:          "SAT solver returned UNKNOWN during candidate synthesis",
			}, nil
		}
		if err := rup.VerifyModel(synthCNF.NumVars, synthCNF.Clauses, synthRes.Model); err != nil {
			return nil, fmt.Errorf("bmc: bool CEGIS model verification failed: %w", err)
		}

		paramVals := make(map[string]bool, len(spec.ParamVars))
		paramConsts := make(map[string]sat.BoolExpr, len(spec.ParamVars))
		for i, p := range spec.ParamVars {
			enc := fmt.Sprintf("cegis_p%d_%s", i, p)
			val := false
			if idx, ok := synthVarMap[enc]; ok && idx >= 0 && idx < len(synthRes.Model) {
				val = synthRes.Model[idx]
			}
			paramVals[p] = val
			paramConsts[p] = sat.BConst{Val: val}
		}

		candStr := formatBoolMap(spec.ParamVars, paramVals)

		// 2. Verify step.
		if spec.Target != nil {
			inExprs := make(map[string]sat.BoolExpr, len(spec.InputVars))
			for i, v := range spec.InputVars {
				inExprs[v] = sat.BVar{Name: fmt.Sprintf("cegis_x%d_%s", i, v)}
			}
			targetSub, err := substBoolExpr(spec.Target, inExprs, spec.InputVars)
			if err != nil {
				return nil, fmt.Errorf("bmc: target subst: %w", err)
			}
			tmpl := spec.Template(paramConsts, inExprs)
			if tmpl == nil {
				return nil, fmt.Errorf("bmc: template returned nil during verification")
			}
			mismatch := sat.BXor{L: tmpl, R: targetSub}
			verifCNF, verifVarMap := sat.EncodeTseitin(mismatch)
			verifRes := sat.Solve(verifCNF, true)

			switch verifRes.Status {
			case "UNSAT":
				if err := rup.VerifyUNSAT(verifCNF.NumVars, verifCNF.Clauses, verifRes.RUPTrace); err != nil {
					return nil, fmt.Errorf("bmc: bool CEGIS equivalence RUP verification failed: %w", err)
				}
				return &SynthResult{
					Status:          "PROVED",
					Mode:            "bool_cegis",
					Candidate:       candStr,
					ParamMap:        paramVals,
					Iterations:      iter,
					Counterexamples: formatAllCexs(),
					BoolCexs:        cexs,
					RUPTrace:        slices.Clone(verifRes.RUPTrace),
					Proof: &ProofArtifact{
						CNF:      verifCNF,
						RUPTrace: slices.Clone(verifRes.RUPTrace),
						Verified: true,
					},
					Reason: "synthesized parameters match target on all Boolean inputs (RUP-verified)",
				}, nil

			case "SAT":
				if err := rup.VerifyModel(verifCNF.NumVars, verifCNF.Clauses, verifRes.Model); err != nil {
					return nil, fmt.Errorf("bmc: bool CEGIS counterexample verification failed: %w", err)
				}
				cx := make(map[string]bool, len(spec.InputVars))
				for i, v := range spec.InputVars {
					enc := fmt.Sprintf("cegis_x%d_%s", i, v)
					if idx, ok := verifVarMap[enc]; ok && idx >= 0 && idx < len(verifRes.Model) {
						cx[v] = verifRes.Model[idx]
					}
				}
				if !addCex(cx) {
					return &SynthResult{
						Status:          "UNKNOWN",
						Mode:            "bool_cegis",
						Candidate:       candStr,
						ParamMap:        paramVals,
						Iterations:      iter,
						Counterexamples: formatAllCexs(),
						BoolCexs:        cexs,
						Reason:          "verification repeated an existing counterexample",
					}, nil
				}
				continue

			default:
				return &SynthResult{
					Status:          "UNKNOWN",
					Mode:            "bool_cegis",
					Candidate:       candStr,
					ParamMap:        paramVals,
					Iterations:      iter,
					Counterexamples: formatAllCexs(),
					BoolCexs:        cexs,
					Reason:          "SAT solver returned UNKNOWN during candidate verification",
				}, nil
			}
		}

		// Oracle-only mode: exhaustive check over all 2^|InputVars| assignments when small.
		if len(spec.InputVars) > maxBoolExhaustiveVars {
			return &SynthResult{
				Status:          "BOUNDED",
				Mode:            "bool_cegis",
				Candidate:       candStr,
				ParamMap:        paramVals,
				Iterations:      iter,
				Counterexamples: formatAllCexs(),
				BoolCexs:        cexs,
				Reason:          fmt.Sprintf("oracle input space 2^%d exceeds exhaustive verification limit 2^%d", len(spec.InputVars), maxBoolExhaustiveVars),
			}, nil
		}

		cx, err := findBoolOracleCounterexample(spec, paramVals)
		if err != nil {
			return nil, err
		}
		if cx != nil {
			if !addCex(cx) {
				return &SynthResult{
					Status:          "UNKNOWN",
					Mode:            "bool_cegis",
					Candidate:       candStr,
					ParamMap:        paramVals,
					Iterations:      iter,
					Counterexamples: formatAllCexs(),
					BoolCexs:        cexs,
					Reason:          "oracle behaved inconsistently on repeated counterexample",
				}, nil
			}
			continue
		}

		return &SynthResult{
			Status:          "PROVED",
			Mode:            "bool_cegis",
			Candidate:       candStr,
			ParamMap:        paramVals,
			Iterations:      iter,
			Counterexamples: formatAllCexs(),
			BoolCexs:        cexs,
			Reason:          fmt.Sprintf("exhaustively verified against oracle on all 2^%d Boolean inputs", len(spec.InputVars)),
		}, nil
	}

	return &SynthResult{
		Status:          "UNKNOWN",
		Mode:            "bool_cegis",
		Iterations:      maxIter,
		Counterexamples: formatAllCexs(),
		BoolCexs:        cexs,
		Reason:          fmt.Sprintf("CEGIS reached max iterations (%d) without converging", maxIter),
	}, nil
}

func findBoolOracleCounterexample(spec BoolSpec, paramVals map[string]bool) (map[string]bool, error) {
	n := len(spec.InputVars)
	total := 1 << n
	env := make(map[string]bool, len(spec.ParamVars)+n)
	pExpr := make(map[string]sat.BoolExpr, len(spec.ParamVars))
	iExpr := make(map[string]sat.BoolExpr, n)
	for i, p := range spec.ParamVars {
		enc := fmt.Sprintf("p_%d_%s", i, p)
		pExpr[p] = sat.BVar{Name: enc}
		env[enc] = paramVals[p]
	}
	for i, v := range spec.InputVars {
		enc := fmt.Sprintf("x_%d_%s", i, v)
		iExpr[v] = sat.BVar{Name: enc}
	}
	tmpl := spec.Template(pExpr, iExpr)
	if tmpl == nil {
		return nil, fmt.Errorf("bmc: template returned nil during oracle verification")
	}

	inputs := make(map[string]bool, n)
	for mask := 0; mask < total; mask++ {
		for i, v := range spec.InputVars {
			bit := (mask>>i)&1 == 1
			inputs[v] = bit
			env[fmt.Sprintf("x_%d_%s", i, v)] = bit
		}
		got, err := EvalBoolExpr(tmpl, env)
		if err != nil {
			return nil, fmt.Errorf("bmc: eval template on oracle input: %w", err)
		}
		want := spec.Oracle(inputs)
		if got != want {
			cp := make(map[string]bool, n)
			for k, val := range inputs {
				cp[k] = val
			}
			return cp, nil
		}
	}
	return nil, nil
}

func checkUniqueNames(names []string, kind string) error {
	seen := make(map[string]bool, len(names))
	for _, n := range names {
		if n == "" {
			return fmt.Errorf("bmc: empty %s variable name", kind)
		}
		if seen[n] {
			return fmt.Errorf("bmc: duplicate %s variable %q", kind, n)
		}
		seen[n] = true
	}
	return nil
}

func formatBoolMapKey(vars []string, m map[string]bool) string {
	var sb strings.Builder
	for _, v := range vars {
		if m[v] {
			sb.WriteByte('1')
		} else {
			sb.WriteByte('0')
		}
	}
	return sb.String()
}

func formatBoolMap(vars []string, m map[string]bool) string {
	parts := make([]string, len(vars))
	for i, v := range vars {
		parts[i] = fmt.Sprintf("%s=%t", v, m[v])
	}
	return "{" + strings.Join(parts, ", ") + "}"
}
