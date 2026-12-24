package corelang

import (
	"fmt"
	"os"
	"regexp"
	"strconv"
	"strings"

	"noether/internal/vade"
)

var (
	reEq          = regexp.MustCompile(`^\s*(?:(\d+)\s*\*?\s*)?x\s*\+\s*(?:(\d+)\s*\*?\s*)?y(?:\s*\+\s*(?:(\d+)\s*\*?\s*)?[cs])?\s*=\s*(?:(\d+)\s*\*?\s*)?z\s*$`)
	reRefute      = regexp.MustCompile(`^\s*(?:(\d+)\s*\*?\s*)?c(?:\s*([+-])\s*(\d+))?\s+for\s+c\s*>=\s*(\d+)\s*$`)
	reSOSSquare   = regexp.MustCompile(`^\s*([^\s*]+)\s*\*\s*\((.+)\)\s*\^\s*2\s*$`)
	reDiscoverHdr       = regexp.MustCompile(`^discover\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{$`)
	reDiscoverRamseyHdr = regexp.MustCompile(`^discover_ramsey\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{$`)
	reDiscoverVDWHdr    = regexp.MustCompile(`^discover_vdw\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{$`)
	reEvolveHdr         = regexp.MustCompile(`^evolve\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{$`)
	reClaimHdr          = regexp.MustCompile(`^claim\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(poly_eq|sos|sos_synth)\s*\{$`)
)

// ParseFile reads and parses a `.ncore` source file.
func ParseFile(path string) (*Program, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("corelang: read %q: %w", path, err)
	}
	return Parse(string(data))
}

// Parse parses Noether-Core (.ncore) source text into a Program AST.
func Parse(src string) (*Program, error) {
	prog := &Program{}
	lines := strings.Split(strings.ReplaceAll(src, "\r\n", "\n"), "\n")

	for i := 0; i < len(lines); i++ {
		line := stripComment(lines[i])
		if line == "" {
			continue
		}
		lineNo := i + 1

		// Top-level directives.
		if strings.HasPrefix(line, "workspace ") {
			val := strings.TrimSpace(strings.TrimPrefix(line, "workspace"))
			prog.Workspace = strings.Trim(val, `"'`)
			continue
		}
		if strings.HasPrefix(line, "backend ") {
			rest := strings.TrimSpace(strings.TrimPrefix(line, "backend"))
			if strings.HasPrefix(rest, "portfolio") {
				prog.Backend = "portfolio"
				br := strings.TrimSpace(strings.TrimPrefix(rest, "portfolio"))
				if br != "" {
					list, err := parseStringList(br)
					if err != nil {
						return nil, fmt.Errorf("line %d: invalid portfolio list: %w", lineNo, err)
					}
					prog.Portfolio = list
				}
			} else {
				prog.Backend = strings.Trim(rest, `"'`)
			}
			continue
		}
		if strings.HasPrefix(line, "cross_check ") {
			b, err := parseBool(strings.TrimPrefix(line, "cross_check "))
			if err != nil {
				return nil, fmt.Errorf("line %d: %w", lineNo, err)
			}
			prog.CrossCheck = b
			continue
		}

		// Block headers.
		if m := reDiscoverRamseyHdr.FindStringSubmatch(line); m != nil {
			block, nextI, err := parseCombinatorialBlock(m[1], "graph_ramsey", lines, i+1)
			if err != nil {
				return nil, err
			}
			prog.Combinatorials = append(prog.Combinatorials, block)
			i = nextI
			continue
		}
		if m := reDiscoverVDWHdr.FindStringSubmatch(line); m != nil {
			block, nextI, err := parseCombinatorialBlock(m[1], "vdw", lines, i+1)
			if err != nil {
				return nil, err
			}
			prog.Combinatorials = append(prog.Combinatorials, block)
			i = nextI
			continue
		}
		if m := reDiscoverHdr.FindStringSubmatch(line); m != nil {
			block, nextI, err := parseDiscoverBlock(m[1], lines, i+1)
			if err != nil {
				return nil, err
			}
			prog.Discovers = append(prog.Discovers, block)
			i = nextI
			continue
		}
		if m := reEvolveHdr.FindStringSubmatch(line); m != nil {
			block, nextI, err := parseEvolveBlock(m[1], lines, i+1)
			if err != nil {
				return nil, err
			}
			prog.Evolves = append(prog.Evolves, block)
			i = nextI
			continue
		}
		if m := reClaimHdr.FindStringSubmatch(line); m != nil {
			block, nextI, err := parseClaimBlock(m[1], m[2], lines, i+1)
			if err != nil {
				return nil, err
			}
			prog.Claims = append(prog.Claims, block)
			i = nextI
			continue
		}

		return nil, fmt.Errorf("line %d: unexpected statement %q", lineNo, line)
	}
	return prog, nil
}

func parseDiscoverBlock(name string, lines []string, start int) (DiscoverBlock, int, error) {
	blk := DiscoverBlock{
		Name:      name,
		A:         1,
		B:         1,
		D:         1,
		ShiftStep: 1,
		Colors:    3,
	}
	for i := start; i < len(lines); i++ {
		line := stripComment(lines[i])
		if line == "" {
			continue
		}
		if line == "}" {
			return blk, i, nil
		}
		lineNo := i + 1
		key, val, ok := splitKV(line)
		if !ok {
			return blk, i, fmt.Errorf("line %d: expected 'key: value' inside discover %s, got %q", lineNo, name, line)
		}
		switch key {
		case "equation", "eq":
			a, b, step, d, err := parseEquation(val)
			if err != nil {
				return blk, i, fmt.Errorf("line %d: %w", lineNo, err)
			}
			blk.A, blk.B, blk.ShiftStep, blk.D = a, b, step, d
		case "colors":
			n, err := strconv.Atoi(val)
			if err != nil || n < 1 {
				return blk, i, fmt.Errorf("line %d: invalid colors %q", lineNo, val)
			}
			blk.Colors = n
		case "distinct":
			b, err := parseBool(val)
			if err != nil {
				return blk, i, fmt.Errorf("line %d: %w", lineNo, err)
			}
			blk.Distinct = b
		case "shifts":
			if strings.Contains(val, "..") {
				parts := strings.SplitN(val, "..", 2)
				s0, e1 := strconv.Atoi(strings.TrimSpace(parts[0]))
				s1, e2 := strconv.Atoi(strings.TrimSpace(parts[1]))
				if e1 != nil || e2 != nil || s1 < s0 {
					return blk, i, fmt.Errorf("line %d: invalid shift range %q", lineNo, val)
				}
				blk.StartShift, blk.EndShift = s0, s1
				blk.Shifts = nil
			} else {
				list, err := parseIntList(val)
				if err != nil {
					return blk, i, fmt.Errorf("line %d: invalid shifts list %q: %w", lineNo, val, err)
				}
				blk.Shifts = list
			}
		case "max_n":
			n, err := strconv.Atoi(val)
			if err != nil || n < 1 {
				return blk, i, fmt.Errorf("line %d: invalid max_n %q", lineNo, val)
			}
			blk.MaxN = n
		case "refute":
			cj, err := parseRefute(name, len(blk.RefuteConjectures)+1, val)
			if err != nil {
				return blk, i, fmt.Errorf("line %d: %w", lineNo, err)
			}
			blk.RefuteConjectures = append(blk.RefuteConjectures, cj)
		case "lift":
			lv := strings.ToLower(strings.TrimSpace(val))
			switch lv {
			case "auto lean4", "lean4":
				blk.AutoLift = true
				blk.LeanCheck = true
			case "auto":
				blk.AutoLift = true
				blk.LeanCheck = false
			case "none", "off", "false":
				blk.AutoLift = false
				blk.LeanCheck = false
			default:
				return blk, i, fmt.Errorf("line %d: invalid lift mode %q (want 'auto lean4', 'auto', or 'none')", lineNo, val)
			}
		case "literature":
			blk.LiteratureStatus = strings.Trim(val, `"'`)
		default:
			return blk, i, fmt.Errorf("line %d: unknown discover key %q", lineNo, key)
		}
	}
	return blk, len(lines), fmt.Errorf("unclosed discover block %q", name)
}

func parseCombinatorialBlock(name, kind string, lines []string, start int) (CombinatorialBlock, int, error) {
	blk := CombinatorialBlock{
		Name: name,
		Kind: kind,
	}
	for i := start; i < len(lines); i++ {
		line := stripComment(lines[i])
		if line == "" {
			continue
		}
		if line == "}" {
			if kind == "graph_ramsey" && (blk.R < 2 || blk.S < 2) {
				return blk, i, fmt.Errorf("discover_ramsey %s requires 'r: >=2' and 's: >=2'", name)
			}
			if kind == "vdw" && len(blk.Ks) == 0 && (blk.Colors < 1 || blk.K < 2) {
				return blk, i, fmt.Errorf("discover_vdw %s requires 'colors: >=1' and 'k: >=2' (or 'ks: [...]')", name)
			}
			return blk, i, nil
		}
		lineNo := i + 1
		key, val, ok := splitKV(line)
		if !ok {
			return blk, i, fmt.Errorf("line %d: expected 'key: value' inside %s %s, got %q", lineNo, kind, name, line)
		}
		switch key {
		case "r":
			n, err := strconv.Atoi(val)
			if err != nil || n < 2 {
				return blk, i, fmt.Errorf("line %d: invalid r %q", lineNo, val)
			}
			blk.R = n
		case "s":
			n, err := strconv.Atoi(val)
			if err != nil || n < 2 {
				return blk, i, fmt.Errorf("line %d: invalid s %q", lineNo, val)
			}
			blk.S = n
		case "colors":
			n, err := strconv.Atoi(val)
			if err != nil || n < 1 {
				return blk, i, fmt.Errorf("line %d: invalid colors %q", lineNo, val)
			}
			blk.Colors = n
		case "k":
			n, err := strconv.Atoi(val)
			if err != nil || n < 2 {
				return blk, i, fmt.Errorf("line %d: invalid k %q", lineNo, val)
			}
			blk.K = n
		case "ks":
			list, err := parseIntList(val)
			if err != nil || len(list) == 0 {
				return blk, i, fmt.Errorf("line %d: invalid ks list %q", lineNo, val)
			}
			blk.Ks = list
		case "max_n":
			n, err := strconv.Atoi(val)
			if err != nil || n < 1 {
				return blk, i, fmt.Errorf("line %d: invalid max_n %q", lineNo, val)
			}
			blk.MaxN = n
		case "literature":
			blk.LiteratureStatus = strings.Trim(val, `"'`)
		default:
			return blk, i, fmt.Errorf("line %d: unknown %s key %q", lineNo, kind, key)
		}
	}
	return blk, len(lines), fmt.Errorf("unclosed %s block %q", kind, name)
}

func parseEvolveBlock(name string, lines []string, start int) (EvolveBlock, int, error) {
	blk := EvolveBlock{
		Name:            name,
		TotalEnergyMs:   90000,
		InitialEnergyMs: 15000,
		MaxOrganisms:    8,
		MaxShifts:       5,
		MaxN:            320,
	}
	for i := start; i < len(lines); i++ {
		line := stripComment(lines[i])
		if line == "" {
			continue
		}
		if line == "}" {
			return blk, i, nil
		}
		lineNo := i + 1
		key, val, ok := splitKV(line)
		if !ok {
			return blk, i, fmt.Errorf("line %d: expected 'key: value' inside evolve %s, got %q", lineNo, name, line)
		}
		switch key {
		case "seed":
			n, err := strconv.ParseInt(val, 10, 64)
			if err != nil {
				return blk, i, fmt.Errorf("line %d: invalid seed %q", lineNo, val)
			}
			blk.Seed = n
		case "energy":
			n, err := parseDurationMs(val)
			if err != nil {
				return blk, i, fmt.Errorf("line %d: invalid energy %q", lineNo, val)
			}
			blk.TotalEnergyMs = n
		case "initial_energy":
			n, err := parseDurationMs(val)
			if err != nil {
				return blk, i, fmt.Errorf("line %d: invalid initial_energy %q", lineNo, val)
			}
			blk.InitialEnergyMs = n
		case "max_organisms":
			n, err := strconv.Atoi(val)
			if err != nil || n < 1 {
				return blk, i, fmt.Errorf("line %d: invalid max_organisms %q", lineNo, val)
			}
			blk.MaxOrganisms = n
		case "max_shifts":
			n, err := strconv.Atoi(val)
			if err != nil || n < 1 {
				return blk, i, fmt.Errorf("line %d: invalid max_shifts %q", lineNo, val)
			}
			blk.MaxShifts = n
		case "max_n":
			n, err := strconv.Atoi(val)
			if err != nil || n < 1 {
				return blk, i, fmt.Errorf("line %d: invalid max_n %q", lineNo, val)
			}
			blk.MaxN = n
		case "lift":
			lv := strings.ToLower(strings.TrimSpace(val))
			switch lv {
			case "auto lean4", "lean4":
				blk.AutoLift = true
				blk.LeanCheck = true
			case "auto":
				blk.AutoLift = true
				blk.LeanCheck = false
			case "none", "off", "false":
				blk.AutoLift = false
				blk.LeanCheck = false
			default:
				return blk, i, fmt.Errorf("line %d: invalid lift mode %q", lineNo, val)
			}
		case "skip":
			list, err := parseStringList(val)
			if err != nil {
				return blk, i, fmt.Errorf("line %d: invalid skip list: %w", lineNo, err)
			}
			blk.SkipSpecies = list
		case "seed_family":
			fam, err := parseSeedFamily(val, blk.MaxN)
			if err != nil {
				return blk, i, fmt.Errorf("line %d: %w", lineNo, err)
			}
			blk.Population = append(blk.Population, fam)
		default:
			return blk, i, fmt.Errorf("line %d: unknown evolve key %q", lineNo, key)
		}
	}
	return blk, len(lines), fmt.Errorf("unclosed evolve block %q", name)
}

func parseClaimBlock(name, kind string, lines []string, start int) (ClaimBlock, int, error) {
	blk := ClaimBlock{
		Name: name,
		Kind: kind,
	}
	for i := start; i < len(lines); i++ {
		line := stripComment(lines[i])
		if line == "" {
			continue
		}
		if line == "}" {
			if kind == "poly_eq" && (blk.LHS == "" || blk.RHS == "") {
				return blk, i, fmt.Errorf("claim %s (poly_eq) requires 'lhs == rhs'", name)
			}
			if (kind == "sos" || kind == "sos_synth") && blk.Poly == "" {
				return blk, i, fmt.Errorf("claim %s (%s) requires 'poly: ...'", name, kind)
			}
			return blk, i, nil
		}
		lineNo := i + 1
		if kind == "poly_eq" && strings.Contains(line, "==") {
			parts := strings.SplitN(line, "==", 2)
			blk.LHS = strings.TrimSpace(parts[0])
			blk.RHS = strings.TrimSpace(parts[1])
			continue
		}
		key, val, ok := splitKV(line)
		if !ok {
			return blk, i, fmt.Errorf("line %d: expected statement inside claim %s, got %q", lineNo, name, line)
		}
		switch key {
		case "lhs":
			blk.LHS = val
		case "rhs":
			blk.RHS = val
		case "poly":
			blk.Poly = val
		case "lower_bound":
			blk.LowerBound = val
		case "vars":
			list, err := parseStringList(val)
			if err != nil {
				return blk, i, fmt.Errorf("line %d: invalid vars list: %w", lineNo, err)
			}
			blk.Vars = list
		case "square":
			m := reSOSSquare.FindStringSubmatch(val)
			if m == nil {
				return blk, i, fmt.Errorf("line %d: expected 'square: <coeff> * (<poly>)^2', got %q", lineNo, val)
			}
			blk.SOSTerms = append(blk.SOSTerms, vade.SOSTermSpec{
				Coeff: strings.TrimSpace(m[1]),
				Poly:  strings.TrimSpace(m[2]),
			})
		default:
			return blk, i, fmt.Errorf("line %d: unknown claim key %q", lineNo, key)
		}
	}
	return blk, len(lines), fmt.Errorf("unclosed claim block %q", name)
}

func parseEquation(s string) (a, b, step, d int, err error) {
	m := reEq.FindStringSubmatch(s)
	if m == nil {
		return 0, 0, 0, 0, fmt.Errorf("invalid equation %q (expected e.g. 'x + 2*y + 2*c = z')", s)
	}
	atoiDef := func(raw string, def int) int {
		if raw == "" {
			return def
		}
		v, _ := strconv.Atoi(raw)
		return v
	}
	a = atoiDef(m[1], 1)
	b = atoiDef(m[2], 1)
	step = atoiDef(m[3], 1)
	d = atoiDef(m[4], 1)
	if a < 1 || b < 1 || step < 1 || d < 1 {
		return 0, 0, 0, 0, fmt.Errorf("equation coefficients must be >= 1 in %q", s)
	}
	return a, b, step, d, nil
}

func parseRefute(fam string, idx int, s string) (vade.Conjecture, error) {
	m := reRefute.FindStringSubmatch(s)
	if m == nil {
		return vade.Conjecture{}, fmt.Errorf("invalid refute syntax %q (expected e.g. '42*c + 43 for c >= 0')", s)
	}
	slope := 1
	if m[1] != "" {
		slope, _ = strconv.Atoi(m[1])
	}
	intercept := 0
	if m[3] != "" {
		intercept, _ = strconv.Atoi(m[3])
		if m[2] == "-" {
			intercept = -intercept
		}
	}
	minShift, _ := strconv.Atoi(m[4])
	return vade.Conjecture{
		ID:          fmt.Sprintf("refute_%s_%d", fam, idx),
		Family:      fam,
		FormulaType: "linear",
		Slope:       slope,
		Intercept:   intercept,
		MinShift:    minShift,
	}, nil
}

func parseSeedFamily(s string, defaultMaxN int) (vade.FamilySpec, error) {
	parts := strings.Split(s, "|")
	if len(parts) < 2 {
		return vade.FamilySpec{}, fmt.Errorf("invalid seed_family %q (expected 'name | eq | colors=3 | distinct=false | max_n=320')", s)
	}
	name := strings.TrimSpace(parts[0])
	a, b, step, d, err := parseEquation(strings.TrimSpace(parts[1]))
	if err != nil {
		return vade.FamilySpec{}, err
	}
	fam := vade.FamilySpec{
		Name:             name,
		A:                a,
		B:                b,
		ShiftStep:        step,
		D:                d,
		Colors:           3,
		Distinct:         false,
		MaxN:             defaultMaxN,
		LiteratureStatus: "candidate-novel-unconfirmed",
	}
	for _, opt := range parts[2:] {
		opt = strings.TrimSpace(opt)
		if opt == "" {
			continue
		}
		kv := strings.SplitN(opt, "=", 2)
		if len(kv) != 2 {
			return fam, fmt.Errorf("invalid seed_family option %q", opt)
		}
		k, v := strings.TrimSpace(kv[0]), strings.TrimSpace(kv[1])
		switch k {
		case "colors":
			n, err := strconv.Atoi(v)
			if err != nil || n < 1 {
				return fam, fmt.Errorf("invalid colors %q", v)
			}
			fam.Colors = n
		case "distinct":
			bl, err := parseBool(v)
			if err != nil {
				return fam, err
			}
			fam.Distinct = bl
		case "max_n":
			n, err := strconv.Atoi(v)
			if err != nil || n < 1 {
				return fam, fmt.Errorf("invalid max_n %q", v)
			}
			fam.MaxN = n
		case "literature":
			fam.LiteratureStatus = v
		default:
			return fam, fmt.Errorf("unknown seed_family option %q", k)
		}
	}
	return fam, nil
}

func stripComment(line string) string {
	for _, tok := range []string{"//", "#"} {
		if idx := strings.Index(line, tok); idx >= 0 {
			line = line[:idx]
		}
	}
	return strings.TrimSpace(line)
}

func splitKV(line string) (key, val string, ok bool) {
	idx := strings.IndexByte(line, ':')
	if idx < 0 {
		return "", "", false
	}
	return strings.TrimSpace(line[:idx]), strings.TrimSpace(line[idx+1:]), true
}

func parseBool(s string) (bool, error) {
	switch strings.ToLower(strings.TrimSpace(s)) {
	case "true", "yes", "on":
		return true, nil
	case "false", "no", "off":
		return false, nil
	default:
		return false, fmt.Errorf("invalid bool %q", s)
	}
}

func parseDurationMs(s string) (int64, error) {
	s = strings.TrimSpace(strings.TrimSuffix(strings.TrimSpace(s), "ms"))
	v, err := strconv.ParseInt(s, 10, 64)
	if err != nil || v <= 0 {
		return 0, fmt.Errorf("invalid duration ms %q", s)
	}
	return v, nil
}

func parseStringList(s string) ([]string, error) {
	s = strings.TrimSpace(s)
	s = strings.TrimPrefix(s, "[")
	s = strings.TrimSuffix(s, "]")
	if strings.TrimSpace(s) == "" {
		return nil, nil
	}
	raw := strings.Split(s, ",")
	out := make([]string, 0, len(raw))
	for _, item := range raw {
		tok := strings.Trim(strings.TrimSpace(item), `"'`)
		if tok != "" {
			out = append(out, tok)
		}
	}
	return out, nil
}

func parseIntList(s string) ([]int, error) {
	items, err := parseStringList(s)
	if err != nil {
		return nil, err
	}
	out := make([]int, 0, len(items))
	for _, it := range items {
		v, err := strconv.Atoi(it)
		if err != nil {
			return nil, fmt.Errorf("expected int, got %q", it)
		}
		out = append(out, v)
	}
	return out, nil
}
