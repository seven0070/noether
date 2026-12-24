package corelang

import (
	"encoding/json"
	"fmt"
	"strings"

	"noether/internal/vade"
)

// FormatEquation renders a*x + b*y + k*c = d*z in clean canonical notation.
func FormatEquation(a, b, step, d int) string {
	term := func(coef int, v string) string {
		if coef <= 1 {
			return v
		}
		return fmt.Sprintf("%d*%s", coef, v)
	}
	return fmt.Sprintf("%s + %s + %s = %s", term(a, "x"), term(b, "y"), term(step, "c"), term(d, "z"))
}

// TranslateProgram deterministically translates a parsed .ncore Program into
// `english`, `latex`, `lean4`, `json`, or canonical `ncore`.
func TranslateProgram(prog *Program, target string) (string, error) {
	switch strings.ToLower(strings.TrimSpace(target)) {
	case "english", "en":
		return toEnglish(prog), nil
	case "latex", "tex":
		return toLaTeX(prog), nil
	case "lean4", "lean":
		return toLean4(prog), nil
	case "json":
		bundle := map[string]any{
			"campaign": prog.ToCampaignSpec("ncore_campaign"),
			"evolves":  prog.ToEvolveSpecs(),
		}
		b, err := json.MarshalIndent(bundle, "", "  ")
		if err != nil {
			return "", err
		}
		return string(b) + "\n", nil
	case "ncore", "canonical":
		return toCanonicalNCore(prog), nil
	default:
		return "", fmt.Errorf("unsupported translate target %q (valid: english, latex, lean4, json, ncore)", target)
	}
}

func toEnglish(p *Program) string {
	var sb strings.Builder
	sb.WriteString("Noether-Core Program Summary\n")
	if p.Backend != "" {
		if p.Backend == "portfolio" && len(p.Portfolio) > 0 {
			fmt.Fprintf(&sb, "Solver strategy: race %s concurrently and verify the winner with the frozen checker.\n", strings.Join(p.Portfolio, ", "))
		} else {
			fmt.Fprintf(&sb, "Solver strategy: %s (all outputs checked by the frozen checker).\n", p.Backend)
		}
	}
	for _, d := range p.Discovers {
		dist := "ordinary variables (repeats allowed)"
		if d.Distinct {
			dist = "distinct variables (x, y, z must all differ)"
		}
		shiftDesc := fmt.Sprintf("shifts %d through %d", d.StartShift, d.EndShift)
		if len(d.Shifts) > 0 {
			shiftDesc = fmt.Sprintf("shifts %v", d.Shifts)
		}
		liftDesc := "finite exact values only"
		if d.AutoLift && d.LeanCheck {
			liftDesc = "automatically prove the infinite formula in pure-kernel Lean 4"
		} else if d.AutoLift {
			liftDesc = "automatically generate a symbolic Lean 4 infinite proof"
		}
		fmt.Fprintf(&sb, "- Discover %s: for %d colors and %s, solve %s across %s, then %s.\n",
			d.Name, d.Colors, dist, FormatEquation(d.A, d.B, d.ShiftStep, d.D), shiftDesc, liftDesc)
		for _, r := range d.RefuteConjectures {
			fmt.Fprintf(&sb, "  * Test and try to refute the seeded guess %s for all c at least %d.\n",
				vade.FormatLinear(r.Slope, r.Intercept), r.MinShift)
		}
	}
	for _, cb := range p.Combinatorials {
		if cb.Kind == "graph_ramsey" {
			fmt.Fprintf(&sb, "- Discover Graph Ramsey %s: find the exact threshold R(%d, %d) (up to N = %d) with TCB-verified SAT coloring and UNSAT DRAT proof.\n",
				cb.Name, cb.R, cb.S, cb.MaxN)
		} else if len(cb.Ks) > 0 {
			fmt.Fprintf(&sb, "- Discover van der Waerden %s: find the exact asymmetric threshold W(%s) (up to N = %d) with TCB-verified SAT coloring and UNSAT DRAT proof.\n",
				cb.Name, joinInts(cb.Ks, ", "), cb.MaxN)
		} else {
			fmt.Fprintf(&sb, "- Discover van der Waerden %s: find the exact threshold W(%d; %d) (up to N = %d) with TCB-verified SAT coloring and UNSAT DRAT proof.\n",
				cb.Name, cb.K, cb.Colors, cb.MaxN)
		}
	}
	for _, e := range p.Evolves {
		fmt.Fprintf(&sb, "- Evolve %s (Proof-Life): start with %d seeded families under a strict %d ms compute-energy pool (max %d organisms).\n",
			e.Name, len(e.Population), e.TotalEnergyMs, e.MaxOrganisms)
	}
	for _, c := range p.Claims {
		switch c.Kind {
		case "poly_eq":
			fmt.Fprintf(&sb, "- Algebraic claim %s: check whether %s equals %s everywhere (or find a counterexample).\n",
				c.Name, c.LHS, c.RHS)
		case "sos_synth":
			lb := c.LowerBound
			if lb == "" {
				lb = "auto"
			}
			fmt.Fprintf(&sb, "- Autonomous SOS synthesis %s: discover exact rational squares certifying %s >= %s (or refute with a counterexample).\n",
				c.Name, c.Poly, lb)
		default:
			lb := c.LowerBound
			if lb == "" {
				lb = "0"
			}
			fmt.Fprintf(&sb, "- SOS inequality claim %s: verify %s is at least %s using %d exact rational squares.\n",
				c.Name, c.Poly, lb, len(c.SOSTerms))
		}
	}
	return sb.String()
}

func toLaTeX(p *Program) string {
	var sb strings.Builder
	sb.WriteString("% Translated deterministically by Noether-Core\n")
	for _, d := range p.Discovers {
		sym := "R"
		if d.Distinct {
			sym = "WR"
		}
		eq := strings.ReplaceAll(FormatEquation(d.A, d.B, d.ShiftStep, d.D), "*", "")
		fmt.Fprintf(&sb, "\\text{%s}:\\quad %s_{%d}(%s)", latexEscape(d.Name), sym, d.Colors, eq)
		if len(d.Shifts) > 0 {
			fmt.Fprintf(&sb, ",\\quad c \\in \\{%s\\}", joinInts(d.Shifts, ", "))
		} else {
			fmt.Fprintf(&sb, ",\\quad c \\in [%d, %d]", d.StartShift, d.EndShift)
		}
		sb.WriteString("\\\\\n")
	}
	for _, cb := range p.Combinatorials {
		if cb.Kind == "graph_ramsey" {
			fmt.Fprintf(&sb, "\\text{%s}:\\quad R(%d, %d)\\\\\n", latexEscape(cb.Name), cb.R, cb.S)
		} else if len(cb.Ks) > 0 {
			fmt.Fprintf(&sb, "\\text{%s}:\\quad W(%s)\\\\\n", latexEscape(cb.Name), joinInts(cb.Ks, ", "))
		} else {
			fmt.Fprintf(&sb, "\\text{%s}:\\quad W(%d; %d)\\\\\n", latexEscape(cb.Name), cb.K, cb.Colors)
		}
	}
	for _, e := range p.Evolves {
		fmt.Fprintf(&sb, "\\text{Proof-Life } %s:\\quad E_{\\text{total}} = %d\\,\\text{ms},\\; N_{\\max} = %d\\\\\n",
			latexEscape(e.Name), e.TotalEnergyMs, e.MaxOrganisms)
	}
	for _, c := range p.Claims {
		switch c.Kind {
		case "poly_eq":
			lhs := strings.ReplaceAll(c.LHS, "*", " ")
			rhs := strings.ReplaceAll(c.RHS, "*", " ")
			fmt.Fprintf(&sb, "\\text{%s}:\\quad %s = %s\\\\\n", latexEscape(c.Name), lhs, rhs)
		case "sos_synth":
			lb := c.LowerBound
			if lb == "" {
				lb = "L^*"
			}
			fmt.Fprintf(&sb, "\\text{%s}:\\quad %s \\ge %s \\quad (\\text{autonomous } \\mathbb{Q}\\text{-SOS})\\\\\n",
				latexEscape(c.Name), strings.ReplaceAll(c.Poly, "*", ""), lb)
		default:
			lb := c.LowerBound
			if lb == "" {
				lb = "0"
			}
			var sq []string
			for _, t := range c.SOSTerms {
				sq = append(sq, fmt.Sprintf("%s(%s)^2", t.Coeff, strings.ReplaceAll(t.Poly, "*", "")))
			}
			fmt.Fprintf(&sb, "\\text{%s}:\\quad %s - %s = %s \\ge 0\\\\\n",
				latexEscape(c.Name), strings.ReplaceAll(c.Poly, "*", ""), lb, strings.Join(sq, " + "))
		}
	}
	return sb.String()
}

func toLean4(p *Program) string {
	var sb strings.Builder
	sb.WriteString("/- Translated deterministically by Noether-Core -/\n")
	sb.WriteString("namespace NoetherCoreSpec\n\n")
	for _, d := range p.Discovers {
		fmt.Fprintf(&sb, "-- Family %s: %d-color, distinct=%v, %s\n", d.Name, d.Colors, d.Distinct, FormatEquation(d.A, d.B, d.ShiftStep, d.D))
		if len(d.Shifts) > 0 {
			fmt.Fprintf(&sb, "-- Evaluate shifts: %v (lift=%v)\n\n", d.Shifts, d.AutoLift)
		} else {
			fmt.Fprintf(&sb, "-- Evaluate shifts: %d..%d (lift=%v)\n\n", d.StartShift, d.EndShift, d.AutoLift)
		}
	}
	for _, cb := range p.Combinatorials {
		if cb.Kind == "graph_ramsey" {
			fmt.Fprintf(&sb, "-- Graph Ramsey %s: R(%d, %d) (max_n=%d)\n\n", cb.Name, cb.R, cb.S, cb.MaxN)
		} else if len(cb.Ks) > 0 {
			fmt.Fprintf(&sb, "-- van der Waerden %s: W(%s) (max_n=%d)\n\n", cb.Name, joinInts(cb.Ks, ", "), cb.MaxN)
		} else {
			fmt.Fprintf(&sb, "-- van der Waerden %s: W(%d; %d) (max_n=%d)\n\n", cb.Name, cb.K, cb.Colors, cb.MaxN)
		}
	}
	for _, c := range p.Claims {
		switch c.Kind {
		case "poly_eq":
			fmt.Fprintf(&sb, "-- Claim %s (RulePolyEq): %s = %s\n", c.Name, c.LHS, c.RHS)
			fmt.Fprintf(&sb, "def %s_statement : Prop := (%s) = (%s)\n\n", c.Name, c.LHS, c.RHS)
		case "sos_synth":
			lb := c.LowerBound
			if lb == "" {
				lb = "auto"
			}
			fmt.Fprintf(&sb, "-- Claim %s (autonomous Q-SOS -> RuleSOS): %s >= %s\n\n", c.Name, c.Poly, lb)
		default:
			lb := c.LowerBound
			if lb == "" {
				lb = "0"
			}
			fmt.Fprintf(&sb, "-- Claim %s (RuleSOS): %s >= %s (%d rational squares)\n\n", c.Name, c.Poly, lb, len(c.SOSTerms))
		}
	}
	sb.WriteString("end NoetherCoreSpec\n")
	return sb.String()
}

func toCanonicalNCore(p *Program) string {
	var sb strings.Builder
	if p.Workspace != "" {
		fmt.Fprintf(&sb, "workspace %q\n", p.Workspace)
	}
	if p.Backend == "portfolio" {
		if len(p.Portfolio) > 0 {
			fmt.Fprintf(&sb, "backend portfolio [%s]\n", strings.Join(p.Portfolio, ", "))
		} else {
			sb.WriteString("backend portfolio\n")
		}
	} else if p.Backend != "" {
		fmt.Fprintf(&sb, "backend %s\n", p.Backend)
	}
	if p.CrossCheck {
		sb.WriteString("cross_check true\n")
	}

	for _, d := range p.Discovers {
		if sb.Len() > 0 {
			sb.WriteString("\n")
		}
		fmt.Fprintf(&sb, "discover %s {\n", d.Name)
		fmt.Fprintf(&sb, "  equation: %s\n", FormatEquation(d.A, d.B, d.ShiftStep, d.D))
		fmt.Fprintf(&sb, "  colors: %d\n", d.Colors)
		fmt.Fprintf(&sb, "  distinct: %v\n", d.Distinct)
		if len(d.Shifts) > 0 {
			fmt.Fprintf(&sb, "  shifts: [%s]\n", joinInts(d.Shifts, ", "))
		} else {
			fmt.Fprintf(&sb, "  shifts: %d..%d\n", d.StartShift, d.EndShift)
		}
		if d.MaxN > 0 {
			fmt.Fprintf(&sb, "  max_n: %d\n", d.MaxN)
		}
		for _, r := range d.RefuteConjectures {
			fmt.Fprintf(&sb, "  refute: %s for c >= %d\n", vade.FormatLinear(r.Slope, r.Intercept), r.MinShift)
		}
		switch {
		case d.AutoLift && d.LeanCheck:
			sb.WriteString("  lift: auto lean4\n")
		case d.AutoLift:
			sb.WriteString("  lift: auto\n")
		default:
			sb.WriteString("  lift: none\n")
		}
		if d.LiteratureStatus != "" {
			fmt.Fprintf(&sb, "  literature: %s\n", d.LiteratureStatus)
		}
		sb.WriteString("}\n")
	}

	for _, cb := range p.Combinatorials {
		if sb.Len() > 0 {
			sb.WriteString("\n")
		}
		if cb.Kind == "graph_ramsey" {
			fmt.Fprintf(&sb, "discover_ramsey %s {\n", cb.Name)
			fmt.Fprintf(&sb, "  r: %d\n", cb.R)
			fmt.Fprintf(&sb, "  s: %d\n", cb.S)
		} else {
			fmt.Fprintf(&sb, "discover_vdw %s {\n", cb.Name)
			if len(cb.Ks) > 0 {
				fmt.Fprintf(&sb, "  ks: [%s]\n", joinInts(cb.Ks, ", "))
			} else {
				fmt.Fprintf(&sb, "  colors: %d\n", cb.Colors)
				fmt.Fprintf(&sb, "  k: %d\n", cb.K)
			}
		}
		if cb.MaxN > 0 {
			fmt.Fprintf(&sb, "  max_n: %d\n", cb.MaxN)
		}
		if cb.LiteratureStatus != "" {
			fmt.Fprintf(&sb, "  literature: %s\n", cb.LiteratureStatus)
		}
		sb.WriteString("}\n")
	}

	for _, e := range p.Evolves {
		if sb.Len() > 0 {
			sb.WriteString("\n")
		}
		fmt.Fprintf(&sb, "evolve %s {\n", e.Name)
		if e.Seed != 0 {
			fmt.Fprintf(&sb, "  seed: %d\n", e.Seed)
		}
		fmt.Fprintf(&sb, "  energy: %dms\n", e.TotalEnergyMs)
		fmt.Fprintf(&sb, "  initial_energy: %dms\n", e.InitialEnergyMs)
		fmt.Fprintf(&sb, "  max_organisms: %d\n", e.MaxOrganisms)
		fmt.Fprintf(&sb, "  max_shifts: %d\n", e.MaxShifts)
		fmt.Fprintf(&sb, "  max_n: %d\n", e.MaxN)
		if e.AutoLift && e.LeanCheck {
			sb.WriteString("  lift: auto lean4\n")
		} else if e.AutoLift {
			sb.WriteString("  lift: auto\n")
		} else {
			sb.WriteString("  lift: none\n")
		}
		if len(e.SkipSpecies) > 0 {
			fmt.Fprintf(&sb, "  skip: [%s]\n", strings.Join(e.SkipSpecies, ", "))
		}
		for _, f := range e.Population {
			fmt.Fprintf(&sb, "  seed_family: %s | %s | colors=%d | distinct=%v | max_n=%d\n",
				f.Name, FormatEquation(f.A, f.B, f.EffectiveShiftStep(), f.EffectiveD()), f.Colors, f.Distinct, f.MaxN)
		}
		sb.WriteString("}\n")
	}

	for _, c := range p.Claims {
		if sb.Len() > 0 {
			sb.WriteString("\n")
		}
		fmt.Fprintf(&sb, "claim %s : %s {\n", c.Name, c.Kind)
		if c.Kind == "poly_eq" {
			fmt.Fprintf(&sb, "  %s == %s\n", c.LHS, c.RHS)
		} else {
			fmt.Fprintf(&sb, "  poly: %s\n", c.Poly)
			if c.LowerBound != "" {
				fmt.Fprintf(&sb, "  lower_bound: %s\n", c.LowerBound)
			}
			if len(c.Vars) > 0 {
				fmt.Fprintf(&sb, "  vars: [%s]\n", strings.Join(c.Vars, ", "))
			}
			for _, t := range c.SOSTerms {
				fmt.Fprintf(&sb, "  square: %s * (%s)^2\n", t.Coeff, t.Poly)
			}
		}
		sb.WriteString("}\n")
	}
	return sb.String()
}

// TranslateLedger verifies the SHA-256 hash chain of ledgerPath and translates
// every recorded result into `english`, `latex`, or `ncore` with exact epistemic badges.
func TranslateLedger(ledgerPath, target string) (string, error) {
	entries, err := vade.LoadLedger(ledgerPath)
	if err != nil {
		return "", err
	}
	if err := vade.VerifyHashChain(entries); err != nil {
		return "", fmt.Errorf("corelang: refusing to translate corrupt ledger: %w", err)
	}

	var sb strings.Builder
	switch strings.ToLower(strings.TrimSpace(target)) {
	case "english", "en":
		fmt.Fprintf(&sb, "Verified Noether Ledger Translation (%d entries, hash chain valid):\n", len(entries))
		for _, e := range entries {
			switch e.Kind {
			case "exact_value":
				fmt.Fprintf(&sb, "- #%02d [%s] %s at shift %d has exact threshold %d (solver: %s, TCB verified: %v).\n",
					e.Seq, e.EpistemicStatus, e.Family, e.Shift, e.ExactValue, e.Solver, e.VerifiedByTCB)
			case "graph_ramsey", "vdw":
				fmt.Fprintf(&sb, "- #%02d [%s] Combinatorial theorem %s: %s = %d (solver: %s, TCB verified: %v).\n",
					e.Seq, e.EpistemicStatus, e.Family, e.Formula, e.ExactValue, e.Solver, e.VerifiedByTCB)
			case "infinite_theorem":
				fmt.Fprintf(&sb, "- #%02d [%s] Infinite theorem for %s: for all c >= %d, the exact value is %s (Lean 4 verified: %v, novelty: %s).\n",
					e.Seq, e.EpistemicStatus, e.Family, e.MinShift, e.Formula, e.LeanVerified, e.LiteratureStatus)
			case "conjecture_refuted":
				fmt.Fprintf(&sb, "- #%02d [%s] Refuted conjecture for %s: %s failed at shift %d (actual verified value: %d).\n",
					e.Seq, e.EpistemicStatus, e.Family, e.Formula, e.Shift, e.ExactValue)
			case "algebra_cert":
				fmt.Fprintf(&sb, "- #%02d [%s] Algebraic claim %s: %s (%s).\n",
					e.Seq, e.EpistemicStatus, e.Family, e.Formula, e.Detail)
			default:
				fmt.Fprintf(&sb, "- #%02d [%s] %s (%s): %s\n",
					e.Seq, e.EpistemicStatus, e.Family, e.Kind, e.Detail)
			}
		}
		return sb.String(), nil

	case "latex", "tex":
		fmt.Fprintf(&sb, "%% Verified Noether Ledger (%d entries, SHA-256 chain valid)\n", len(entries))
		sb.WriteString("\\begin{itemize}\n")
		for _, e := range entries {
			switch e.Kind {
			case "exact_value":
				fmt.Fprintf(&sb, "  \\item [\\textbf{%s}] \\texttt{%s}, $c=%d$: exact threshold $%d$.\n",
					e.EpistemicStatus, latexEscape(e.Family), e.Shift, e.ExactValue)
			case "graph_ramsey", "vdw":
				fmt.Fprintf(&sb, "  \\item [\\textbf{%s}] \\texttt{%s}: $%s = %d$.\n",
					e.EpistemicStatus, latexEscape(e.Family), e.Formula, e.ExactValue)
			case "infinite_theorem":
				fmt.Fprintf(&sb, "  \\item [\\textbf{%s}] \\texttt{%s}: $\\forall c \\ge %d,\\; %s$ (Lean 4 verified, \\emph{%s}).\n",
					e.EpistemicStatus, latexEscape(e.Family), e.MinShift, strings.ReplaceAll(e.Formula, "*", ""), latexEscape(e.LiteratureStatus))
			case "conjecture_refuted":
				fmt.Fprintf(&sb, "  \\item [\\textbf{%s}] \\texttt{%s}: refuted $%s$ at $c=%d$ (actual $%d$).\n",
					e.EpistemicStatus, latexEscape(e.Family), strings.ReplaceAll(e.Formula, "*", ""), e.Shift, e.ExactValue)
			case "algebra_cert":
				fmt.Fprintf(&sb, "  \\item [\\textbf{%s}] \\texttt{%s}: $%s$.\n",
					e.EpistemicStatus, latexEscape(e.Family), strings.ReplaceAll(e.Formula, "*", " "))
			default:
				fmt.Fprintf(&sb, "  \\item [\\textbf{%s}] \\texttt{%s}: %s.\n",
					e.EpistemicStatus, latexEscape(e.Family), latexEscape(e.Detail))
			}
		}
		sb.WriteString("\\end{itemize}\n")
		return sb.String(), nil

	case "ncore", "canonical":
		fmt.Fprintf(&sb, "// Translated from verified ledger (%d entries, SHA-256 chain valid)\n", len(entries))
		for _, e := range entries {
			switch e.Kind {
			case "infinite_theorem":
				fmt.Fprintf(&sb, "[%s] theorem %s: forall c >= %d, %s  // lean=%v status=%s\n",
					e.EpistemicStatus, e.Family, e.MinShift, e.Formula, e.LeanVerified, e.LiteratureStatus)
			case "graph_ramsey", "vdw":
				fmt.Fprintf(&sb, "[%s] fact %s: %s = %d  // solver=%s\n",
					e.EpistemicStatus, e.Family, e.Formula, e.ExactValue, e.Solver)
			case "exact_value":
				fmt.Fprintf(&sb, "[%s] fact %s(c=%d) = %d  // solver=%s\n",
					e.EpistemicStatus, e.Family, e.Shift, e.ExactValue, e.Solver)
			case "conjecture_refuted":
				fmt.Fprintf(&sb, "[%s] counterexample %s(c=%d) = %d != %s\n",
					e.EpistemicStatus, e.Family, e.Shift, e.ExactValue, e.Formula)
			case "algebra_cert":
				fmt.Fprintf(&sb, "[%s] claim %s: %s\n",
					e.EpistemicStatus, e.Family, e.Formula)
			default:
				fmt.Fprintf(&sb, "[%s] note %s: %s\n", e.EpistemicStatus, e.Family, e.Detail)
			}
		}
		return sb.String(), nil

	default:
		return "", fmt.Errorf("unsupported ledger translate target %q (valid: english, latex, ncore)", target)
	}
}

func latexEscape(s string) string {
	return strings.ReplaceAll(s, "_", `\_`)
}

func joinInts(xs []int, sep string) string {
	parts := make([]string, len(xs))
	for i, x := range xs {
		parts[i] = fmt.Sprintf("%d", x)
	}
	return strings.Join(parts, sep)
}
