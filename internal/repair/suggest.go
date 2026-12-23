package repair

import (
	"fmt"
	"math"
	"math/big"
	"os"
	"regexp"
	"sort"
	"strconv"
	"strings"

	"noether/internal/kernel"
)

// ---------------------------------------------------------------------------
// BETTER-RESULT SUGGESTIONS (opt-in: noether repair <file> --suggest)
//
// For a program that is clean (or was just repaired) repair can propose improvement tweaks:
//
//   larger-dt       FTCS heat step far inside the CFL limit -> the largest power-of-two larger dt that
//                   stays stable, steps scaled down so the simulated horizon dt*steps is unchanged
//   float-to-rat    a Float literal computation whose IEEE evaluation rounds -> the same computation
//                   in exact Rat arithmetic over the exact IEEE values of the literals
//   tighter-interval interval_ulp(lit) of a literal that is exactly representable -> the exact point
//                   interval interval_from_float(lit) (a smaller enclosure that still contains the value)
//
// Rules (all enforced in code and tests):
//   - ADVISORY: suggestions are never applied -- not by --apply, not by anything else.
//   - every suggestion is evaluated INSIDE the sealed sandbox (check + run of the candidate, then a
//     measurement run of both the original and the candidate) and carries measured before/after numbers;
//   - theorem / assert / assert_eq / contract text is never touched: a candidate that changes any
//     protected line is dropped, and a candidate that does not verify clean is dropped;
//   - the epistemic status is capped at CHECKED (never PROVED/CERTIFIED), whatever the verifier says.
// ---------------------------------------------------------------------------

// Metric is one before/after number of a suggestion.
type Metric struct {
	Name     string  `json:"name"`
	Before   float64 `json:"before"`
	After    float64 `json:"after"`
	Better   string  `json:"better"`   // "lower", "higher" or "info"
	Measured bool    `json:"measured"` // true: measured by running the program in the sealed sandbox; false: read from the source text
	Note     string  `json:"note,omitempty"`
}

// Suggestion is one advisory improvement.
type Suggestion struct {
	Class    string        `json:"class"`
	Line     int           `json:"line"`
	OldLine  string        `json:"old_line"`
	NewLine  string        `json:"new_line"`
	Why      string        `json:"why"`
	Primary  string        `json:"primary_metric"`
	Metrics  []Metric      `json:"metrics"`
	Tradeoff string        `json:"tradeoff,omitempty"`
	Status   kernel.Status `json:"status"` // CHECKED at most
	Verified bool          `json:"verified_in_sealed_sandbox"`
	Advisory bool          `json:"advisory"`
	Applied  bool          `json:"applied"` // always false
}

// Runner is implemented by verifiers that can run a program and return what it printed (the sealed
// verifier does, inside the sandbox). Suggestions need it to measure before/after numbers.
type Runner interface {
	RunOutput(file string) (string, error)
}

// capStatus caps a verifier status at CHECKED: suggestions are never PROVED/CERTIFIED.
func capStatus(s kernel.Status) kernel.Status {
	switch s {
	case kernel.StatusProved, kernel.StatusCertified, kernel.StatusChecked:
		return kernel.StatusChecked
	}
	return s
}

type sugCand struct {
	class, why, tradeoff string
	line                 int    // 1-based first changed line
	group                string // candidates in one group are alternatives: the first accepted one wins
	src                  string
	primary              string
	// measure runs both programs with the given probe lines and returns the metrics.
	probe   func() string // appended to the program; prints @@SUGGEST lines
	metrics func(before, after map[string]string) ([]Metric, bool)
}

const sugTag = "@@SUGGEST"

// parseProbe collects "@@SUGGEST key rest" lines.
func parseProbe(out string) map[string]string {
	m := map[string]string{}
	for _, l := range strings.Split(out, "\n") {
		l = strings.TrimSpace(l)
		if !strings.HasPrefix(l, sugTag+" ") {
			continue
		}
		rest := strings.TrimSpace(strings.TrimPrefix(l, sugTag+" "))
		k, v, _ := strings.Cut(rest, " ")
		m[k] = strings.TrimSpace(v)
	}
	return m
}

func parseFloatList(s string) ([]float64, bool) {
	s = strings.TrimSpace(s)
	if !strings.HasPrefix(s, "[") || !strings.HasSuffix(s, "]") {
		return nil, false
	}
	s = strings.TrimSuffix(strings.TrimPrefix(s, "["), "]")
	if strings.TrimSpace(s) == "" {
		return nil, true
	}
	var out []float64
	for _, p := range strings.Split(s, ",") {
		v, err := strconv.ParseFloat(strings.TrimSpace(p), 64)
		if err != nil || math.IsNaN(v) || math.IsInf(v, 0) {
			return nil, false
		}
		out = append(out, v)
	}
	return out, true
}

// callRegion returns the line range [start,end] of the call starting on line index start (until its
// braces/parens balance) and the joined text.
func callRegion(lines []string, start int) (int, string) {
	depth, opened, end := 0, false, start
	for j := start; j < len(lines) && j < start+80; j++ {
		v := codeView(lines[j])
		depth += depthDelta(v, '{', '}') + depthDelta(v, '(', ')')
		if strings.ContainsAny(v, "{(") {
			opened = true
		}
		end = j
		if opened && depth <= 0 {
			break
		}
	}
	return end, strings.Join(lines[start:end+1], "\n")
}

var (
	heatLetRe  = regexp.MustCompile(`^\s*let\s+(?:mut\s+)?([A-Za-z_]\w*)\s*=\s*pde_heat_1d\(`)
	schemeRe   = regexp.MustCompile(`\bscheme\s*:\s*"([^"]*)"`)
	arithLetRe = regexp.MustCompile(`^(\s*let\s+)(mut\s+)?([A-Za-z_]\w*)(\s*=\s*)([0-9_.eEf+\-*/() \t]+?)(\s*(?://.*)?)$`)
	ulpLetRe   = regexp.MustCompile(`^(\s*let\s+(?:mut\s+)?([A-Za-z_]\w*)\s*=\s*)interval_ulp\((` + floatLit + `)\)(\s*(?://.*)?)$`)
)

// --- A. larger-dt ----------------------------------------------------------

func genLargerDt(lines []string, measuredBase func(string) map[string]string) []sugCand {
	var out []sugCand
	for i := 0; i < len(lines); i++ {
		m := heatLetRe.FindStringSubmatch(codeView(lines[i]))
		if m == nil {
			continue
		}
		name := m[1]
		end, region := callRegion(lines, i)
		if sm := schemeRe.FindStringSubmatch(region); sm != nil && sm[1] != "ftcs" {
			continue
		}
		dtM, stM := dtRe.FindAllStringSubmatchIndex(region, -1), stepsRe.FindAllStringSubmatchIndex(region, -1)
		if len(dtM) != 1 || len(stM) != 1 {
			continue
		}
		dtV, ok := parseFloatLit(region[dtM[0][4]:dtM[0][5]])
		steps, err := strconv.ParseInt(region[stM[0][4]:stM[0][5]], 10, 64)
		if !ok || err != nil || dtV <= 0 || steps < 2 {
			continue
		}
		base := measuredBase(name)
		if base == nil {
			continue
		}
		cfl, e1 := strconv.ParseFloat(base["cfl"], 64)
		limit, e2 := strconv.ParseFloat(base["limit"], 64)
		if e1 != nil || e2 != nil || cfl <= 0 || limit <= 0 || cfl > limit {
			continue
		}
		fmax := int64(1)
		for fmax*2 <= 1024 && steps%(fmax*2) == 0 && cfl*float64(fmax*2) <= limit {
			fmax *= 2
		}
		if fmax < 2 {
			continue
		}
		// alternatives from the largest stable factor down: the first one whose measured end-state
		// change is small wins (see max_abs_u_change; >5% of max|u| is not offered)
		for f := fmax; f >= 2; f /= 2 {
			ndt := dtV * float64(f) // exact: power of two
			dtS := strconv.FormatFloat(ndt, 'f', -1, 64)
			if back, _ := strconv.ParseFloat(dtS, 64); back != ndt {
				continue
			}
			if !strings.Contains(dtS, ".") {
				dtS += ".0"
			}
			nsteps := steps / f
			type edit struct {
				a, b int
				s    string
			}
			edits := []edit{{dtM[0][4], dtM[0][5], dtS}, {stM[0][4], stM[0][5], strconv.FormatInt(nsteps, 10)}}
			if edits[0].a < edits[1].a {
				edits[0], edits[1] = edits[1], edits[0]
			}
			nr := region
			for _, e := range edits {
				nr = nr[:e.a] + e.s + nr[e.b:]
			}
			nl := append(append(append([]string(nil), lines[:i]...), strings.Split(nr, "\n")...), lines[end+1:]...)
			first := i
			for k := i; k <= end && k < len(nl); k++ {
				if lines[k] != nl[k] {
					first = k
					break
				}
			}
			dt0, st0, factor := dtV, steps, f
			out = append(out, sugCand{
				class: "larger-dt", group: fmt.Sprintf("dt@%d", i), line: first + 1, src: strings.Join(nl, "\n"), primary: "time_steps",
				why:      fmt.Sprintf("FTCS CFL is %.4g, far inside the limit %.4g: dt %s -> %s (x%d) with steps %d -> %d keeps the simulated horizon dt*steps unchanged and the step still stable", cfl, limit, strings.TrimSuffix(region[dtM[0][4]:dtM[0][5]], "f"), dtS, f, steps, nsteps),
				tradeoff: "fewer steps for the same horizon, but a larger FTCS time step has larger time-discretisation error: see max_abs_u_change (measured); check it against your accuracy needs before adopting",
				probe: func() string {
					return fmt.Sprintf("println(\"%s\", \"cfl\", %s.cfl)\nprintln(\"%s\", \"limit\", %s.cfl_limit)\nprintln(\"%s\", \"u\", %s.u)\n", sugTag, name, sugTag, name, sugTag, name)
				},
				metrics: func(b, a map[string]string) ([]Metric, bool) {
					cb, ca := mustF(b["cfl"]), mustF(a["cfl"])
					lim := mustF(a["limit"])
					ub, ok1 := parseFloatList(b["u"])
					ua, ok2 := parseFloatList(a["u"])
					if !ok1 || !ok2 || len(ub) != len(ua) || len(ub) == 0 || math.IsNaN(ca) || ca > lim {
						return nil, false
					}
					drift, scale := 0.0, 0.0
					for k := range ub {
						drift = math.Max(drift, math.Abs(ub[k]-ua[k]))
						scale = math.Max(scale, math.Abs(ub[k]))
					}
					if drift > 0.05*scale {
						return nil, false // the end state moves too much: not an improvement worth suggesting
					}
					ms := []Metric{
						{Name: "time_steps", Before: float64(st0), After: float64(st0 / factor), Better: "lower", Measured: false, Note: "same simulated horizon dt*steps = " + strconv.FormatFloat(dt0*float64(st0), 'g', 6, 64)},
						{Name: "ftcs_cfl", Before: cb, After: ca, Better: "info", Measured: true, Note: fmt.Sprintf("limit %.4g; the solver itself enforces it", lim)},
						{Name: "max_abs_u_change", Before: 0, After: drift, Better: "lower", Measured: true, Note: fmt.Sprintf("max |u_new - u_old| at the end of the run (max |u_old| = %.4g)", scale)},
					}
					return ms, true
				},
			})
		}
	}
	return out
}

func mustF(s string) float64 {
	v, err := strconv.ParseFloat(strings.TrimSpace(s), 64)
	if err != nil {
		return math.NaN()
	}
	return v
}

// --- B. float -> exact Rat --------------------------------------------------

// arith is a tiny exact/IEEE evaluator for  literal (+|-|*|/) literal  expressions.
type arith struct {
	s   string
	pos int
	err bool
	lit []string // literals in order
}

func (p *arith) ws() {
	for p.pos < len(p.s) && (p.s[p.pos] == ' ' || p.s[p.pos] == '\t') {
		p.pos++
	}
}

// value is the IEEE result and the exact rational result over the same (exact IEEE) inputs.
type avalue struct {
	f float64
	r *big.Rat
}

func (p *arith) expr() avalue {
	v := p.term()
	for {
		p.ws()
		if p.pos < len(p.s) && (p.s[p.pos] == '+' || p.s[p.pos] == '-') {
			op := p.s[p.pos]
			p.pos++
			w := p.term()
			if op == '+' {
				v = avalue{v.f + w.f, new(big.Rat).Add(v.r, w.r)}
			} else {
				v = avalue{v.f - w.f, new(big.Rat).Sub(v.r, w.r)}
			}
			continue
		}
		return v
	}
}

func (p *arith) term() avalue {
	v := p.unary()
	for {
		p.ws()
		if p.pos < len(p.s) && (p.s[p.pos] == '*' || p.s[p.pos] == '/') {
			op := p.s[p.pos]
			p.pos++
			w := p.unary()
			if op == '*' {
				v = avalue{v.f * w.f, new(big.Rat).Mul(v.r, w.r)}
			} else {
				if w.r.Sign() == 0 {
					p.err = true
					return v
				}
				v = avalue{v.f / w.f, new(big.Rat).Quo(v.r, w.r)}
			}
			continue
		}
		return v
	}
}

func (p *arith) unary() avalue {
	p.ws()
	if p.pos < len(p.s) && p.s[p.pos] == '-' {
		p.pos++
		v := p.unary()
		return avalue{-v.f, new(big.Rat).Neg(v.r)}
	}
	return p.atom()
}

func (p *arith) atom() avalue {
	p.ws()
	if p.pos < len(p.s) && p.s[p.pos] == '(' {
		p.pos++
		v := p.expr()
		p.ws()
		if p.pos >= len(p.s) || p.s[p.pos] != ')' {
			p.err = true
			return v
		}
		p.pos++
		return v
	}
	loc := regexp.MustCompile(`^\d[\d_]*(?:\.\d[\d_]*)?(?:[eE][+-]?\d+)?f`).FindString(p.s[p.pos:])
	if loc == "" {
		p.err = true
		return avalue{0, new(big.Rat)}
	}
	p.pos += len(loc)
	v, ok := parseFloatLit(loc)
	if !ok {
		p.err = true
		return avalue{0, new(big.Rat)}
	}
	p.lit = append(p.lit, loc)
	return avalue{v, new(big.Rat).SetFloat64(v)}
}

func genFloatToRatExact(lines []string, protected map[int]bool) []sugCand {
	var out []sugCand
	for i, l := range lines {
		if protected[i+1] {
			continue
		}
		m := arithLetRe.FindStringSubmatch(l)
		if m == nil || strings.Contains(m[2], "mut") {
			continue
		}
		exprText := strings.TrimSpace(m[5])
		if !strings.ContainsAny(exprText, "+-*/") {
			continue
		}
		p := &arith{s: exprText}
		v := p.expr()
		p.ws()
		if p.err || p.pos != len(p.s) || len(p.lit) < 2 {
			continue
		}
		fr := new(big.Rat).SetFloat64(v.f)
		if fr == nil || fr.Cmp(v.r) == 0 {
			continue // Float evaluation is already exact: nothing to gain
		}
		// rewrite every literal L -> rat_exact_ieee(L)
		litRe := regexp.MustCompile(`\d[\d_]*(?:\.\d[\d_]*)?(?:[eE][+-]?\d+)?f`)
		newExpr := litRe.ReplaceAllStringFunc(exprText, func(s string) string { return "rat_exact_ieee(" + s + ")" })
		nl := m[1] + m[3] + ": Rat" + m[4] + newExpr + m[6]
		name := m[3]
		exact := v.r
		inexact := 0
		for _, lit := range p.lit {
			if !strings.HasPrefix(exactnessNote(lit), "the decimal") {
				inexact++
			}
		}
		why := "the Float evaluation of this expression rounds; the same expression over the exact IEEE values of its literals in Rat arithmetic is exact"
		trade := "the binding becomes Rat (exact, unbounded precision, slower)"
		if inexact > 0 {
			trade += fmt.Sprintf("; %d literal(s) are not exactly their decimal in binary64, so the Rat is exact for the IEEE inputs the program already uses, NOT for the written decimals", inexact)
		}
		out = append(out, sugCand{
			class: "float-to-rat", line: i + 1, src: replaceLine(lines, i, nl), primary: "abs_rounding_error",
			why: why, tradeoff: trade,
			probe: func() string { return fmt.Sprintf("println(\"%s\", \"v\", %s)\n", sugTag, name) },
			metrics: func(b, a map[string]string) ([]Metric, bool) {
				bf, err := strconv.ParseFloat(strings.TrimSpace(b["v"]), 64)
				if err != nil {
					return nil, false
				}
				ar, ok := new(big.Rat).SetString(strings.TrimSpace(a["v"]))
				if !ok || ar.Cmp(exact) != 0 {
					return nil, false // the Rat run must reproduce the exact value, otherwise it is not lossless
				}
				berr := new(big.Rat).Sub(new(big.Rat).SetFloat64(bf), exact)
				berr.Abs(berr)
				bv, _ := berr.Float64()
				if bv == 0 {
					return nil, false
				}
				return []Metric{
					{Name: "abs_rounding_error", Before: bv, After: 0, Better: "lower", Measured: true, Note: "|result - exact value of the IEEE inputs|; before: measured Float run, after: measured Rat run equals the exact value"},
				}, true
			},
		})
	}
	return out
}

// --- C. tighter interval enclosure -----------------------------------------

func genTighterInterval(lines []string, protected map[int]bool) []sugCand {
	var out []sugCand
	for i, l := range lines {
		if protected[i+1] {
			continue
		}
		m := ulpLetRe.FindStringSubmatch(l)
		if m == nil {
			continue
		}
		lit := m[3]
		if !strings.HasPrefix(exactnessNote(lit), "the decimal") {
			continue // not exactly representable: the ulp widening is what keeps the written decimal enclosed
		}
		v, _ := parseFloatLit(lit)
		name := m[2]
		nl := m[1] + "interval_from_float(" + lit + ")" + m[4]
		out = append(out, sugCand{
			class: "tighter-interval", line: i + 1, src: replaceLine(lines, i, nl), primary: "interval_width",
			why:      fmt.Sprintf("%s is exactly representable in binary64, so the 1-ulp widening of interval_ulp adds nothing: the exact point interval interval_from_float(%s) still encloses it", strings.TrimSuffix(lit, "f"), lit),
			tradeoff: "none for exactly representable literals; do NOT use this for decimals such as 0.1f where the widening is what encloses the decimal",
			probe:    func() string { return fmt.Sprintf("println(\"%s\", \"iv\", %s)\n", sugTag, name) },
			metrics: func(b, a map[string]string) ([]Metric, bool) {
				blo, bhi, ok1 := parseInterval(b["iv"])
				alo, ahi, ok2 := parseInterval(a["iv"])
				if !ok1 || !ok2 || !(alo <= v && v <= ahi) || (ahi-alo) >= (bhi-blo) {
					return nil, false
				}
				return []Metric{{Name: "interval_width", Before: bhi - blo, After: ahi - alo, Better: "lower", Measured: true, Note: "hi - lo of the bound interval, measured; the new interval still contains " + strings.TrimSuffix(lit, "f")}}, true
			},
		})
	}
	return out
}

func parseInterval(s string) (lo, hi float64, ok bool) {
	s = strings.TrimSpace(s)
	if !strings.HasPrefix(s, "[") || !strings.HasSuffix(s, "]") {
		return
	}
	a, b, found := strings.Cut(strings.Trim(s, "[]"), ",")
	if !found {
		return
	}
	lo, e1 := strconv.ParseFloat(strings.TrimSpace(a), 64)
	hi, e2 := strconv.ParseFloat(strings.TrimSpace(b), 64)
	return lo, hi, e1 == nil && e2 == nil
}

// --- driver -----------------------------------------------------------------

const maxSuggestions = 6

// suggest evaluates every improvement candidate for src (a clean, verified program) inside the
// sealed sandbox. baseline is src's own verified outcome. It returns only suggestions that verify
// clean, leave every protected line untouched and show a measured improvement.
func (s *attemptState) suggest(src string, baseline Outcome, origFrags []string) ([]Suggestion, string) {
	runner, ok := s.ver.(Runner)
	if !ok {
		return nil, "suggestions need the sealed sandbox runner; none available"
	}
	if len(baseline.Diags) != 0 {
		return nil, "suggestions are only offered for a clean (or successfully repaired) program"
	}
	lines := strings.Split(src, "\n")
	prot := protectedLines(lines)

	measure := func(program, probe string) (map[string]string, error) {
		body := strings.TrimRight(program, "\n") + "\n" + probe
		if err := writeSandboxFile(s.file, body); err != nil {
			return nil, err
		}
		out, err := runner.RunOutput(s.file)
		if err != nil {
			return nil, err
		}
		return parseProbe(out), nil
	}
	defer writeSandboxFile(s.file, src)

	var cands []sugCand
	baseCache := map[string]map[string]string{}
	cands = append(cands, genLargerDt(lines, func(name string) map[string]string {
		if b, ok := baseCache[name]; ok {
			return b
		}
		probe := fmt.Sprintf("println(\"%s\", \"cfl\", %s.cfl)\nprintln(\"%s\", \"limit\", %s.cfl_limit)\n", sugTag, name, sugTag, name)
		b, err := measure(src, probe)
		if err != nil || b["cfl"] == "" {
			b = nil
		}
		baseCache[name] = b
		return b
	})...)
	cands = append(cands, genFloatToRatExact(lines, prot)...)
	cands = append(cands, genTighterInterval(lines, prot)...)

	var out []Suggestion
	won := map[string]bool{}
	for _, c := range cands {
		if len(out) >= maxSuggestions {
			break
		}
		if c.group != "" && won[c.group] {
			continue
		}
		if c.src == src || !equalStrings(protectedFragments(strings.Split(c.src, "\n")), origFrags) {
			continue // would touch a protected theorem/assert/contract line: never offered
		}
		vo, err := s.verify(c.src)
		if err != nil || len(vo.Diags) != 0 || vo.Status == kernel.StatusRefuted {
			continue
		}
		bm, err1 := measure(src, c.probe())
		am, err2 := measure(c.src, c.probe())
		if err1 != nil || err2 != nil {
			continue
		}
		ms, good := c.metrics(bm, am)
		if !good {
			continue
		}
		if c.group != "" {
			won[c.group] = true
		}
		ol := ""
		if c.line >= 1 && c.line <= len(lines) {
			ol = lines[c.line-1]
		}
		nl := ""
		if cl := strings.Split(c.src, "\n"); c.line >= 1 && c.line <= len(cl) {
			nl = cl[c.line-1]
		}
		out = append(out, Suggestion{
			Class: c.class, Line: c.line, OldLine: ol, NewLine: nl, Why: c.why, Primary: c.primary, Metrics: ms, Tradeoff: c.tradeoff,
			Status: capStatus(vo.Status), Verified: true, Advisory: true, Applied: false,
		})
	}
	sort.SliceStable(out, func(i, j int) bool { return out[i].Line < out[j].Line })
	return out, ""
}

func writeSandboxFile(path, body string) error { return os.WriteFile(path, []byte(body), 0o600) }
