package repair

import (
	"fmt"
	"math"
	"math/big"
	"regexp"
	"strconv"
	"strings"
)

// ---------------------------------------------------------------------------
// Numeric repair classes. Each one is only offered when the fix is unambiguous and cannot
// weaken a claim; every candidate is still re-verified in the sealed sandbox and rolled back by
// the soundness guard if it touches a protected theorem / assert / contract line.
//
//   5. float-to-rat    E_TYPE_MISMATCH  Float literal bound to a Rat annotation -> rat_exact_ieee(lit)
//   6. float-to-interval E_PROMO_UNCERTIFIED  Interval op Float literal -> interval_from_float(lit)
//   7. cfl-dt-shrink   E_CFL_VIOLATION  oversized FTCS time step -> dt/2^k, steps*2^k
// ---------------------------------------------------------------------------

const floatLit = `-?\d[\d_]*(?:\.\d[\d_]*)?(?:[eE][+-]?\d+)?f`

var (
	ratDeclFloatRe = regexp.MustCompile(`^(\s*(?:pub\s+)?(?:let|const)(?:\s+mut)?\s+[A-Za-z_]\w*\s*:\s*Rat\s*=\s*)(` + floatLit + `)(\s*;?\s*(?://.*)?)$`)
	floatLitRe     = regexp.MustCompile(`(^|[^\w.])(\d[\d_]*(?:\.\d[\d_]*)?(?:[eE][+-]?\d+)?f)\b`)
	cflMsgRe       = regexp.MustCompile(`alpha\*dt/dx\^2 = ([0-9.eE+-]+) > ([0-9.eE+-]+)`)
	dtRe           = regexp.MustCompile(`\bdt(\s*:\s*)(\d[\d_]*(?:\.\d[\d_]*)?(?:[eE][+-]?\d+)?)(f?)`)
	stepsRe        = regexp.MustCompile(`\bsteps(\s*:\s*)(\d+)\b`)
)

func parseFloatLit(lit string) (float64, bool) {
	lit = strings.TrimSuffix(strings.ReplaceAll(lit, "_", ""), "f")
	v, err := strconv.ParseFloat(lit, 64)
	if err != nil || math.IsInf(v, 0) || math.IsNaN(v) {
		return 0, false
	}
	return v, true
}

// exactnessNote states honestly whether the decimal literal is exactly the IEEE-754 value.
func exactnessNote(lit string) string {
	v, ok := parseFloatLit(lit)
	if !ok {
		return ""
	}
	dec, ok := new(big.Rat).SetString(strings.TrimSuffix(strings.ReplaceAll(lit, "_", ""), "f"))
	if !ok {
		return ""
	}
	exact := new(big.Rat).SetFloat64(v)
	if exact == nil {
		return ""
	}
	if dec.Cmp(exact) == 0 {
		return fmt.Sprintf("the decimal %s is exactly representable, so the Rat equals the decimal", strings.TrimSuffix(lit, "f"))
	}
	return fmt.Sprintf("NOT the decimal %s: that is not exactly representable in binary64, so the Rat is the exact IEEE-754 value %s (the program's current Float value is kept, nothing is rounded)", strings.TrimSuffix(lit, "f"), exact.RatString())
}

// genFloatToRat: `let x: Rat = 3.14f` -> `let x: Rat = rat_exact_ieee(3.14f)`. The conversion is
// exact (lossless w.r.t. the Float the program already denotes). Only a bare Float literal on the
// right-hand side is handled; arithmetic expressions are a modelling choice and are refused.
func genFloatToRat(lines []string, d Diag) []cand {
	if d.Expected != "Rat" || d.Actual != "Float" || d.Line < 1 || d.Line > len(lines) {
		return nil
	}
	old := lines[d.Line-1]
	m := ratDeclFloatRe.FindStringSubmatch(old)
	if m == nil {
		return nil
	}
	nlv := m[1] + "rat_exact_ieee(" + m[2] + ")" + m[3]
	return []cand{{class: "float-to-rat", strategy: fmt.Sprintf("explicit exact conversion rat_exact_ieee(%s): %s", m[2], exactnessNote(m[2])),
		line: d.Line, oldLine: old, newLine: nlv, src: replaceLine(lines, d.Line-1, nlv)}}
}

// genPromoInterval: `iv + 3.14f` -> `iv + interval_from_float(3.14f)` (the exact point interval
// containing precisely that Float; NOT interval_ulp, which would widen the claim by a modelling choice).
func genPromoInterval(lines []string, d Diag) []cand {
	if d.Expected != "Interval" || d.Actual != "Float" || d.Line < 1 || d.Line > len(lines) {
		return nil
	}
	rs := []rune(lines[d.Line-1])
	lo, hi := d.Col-1, d.EndCol-1
	if lo < 0 || hi > len(rs) || lo >= hi {
		return nil
	}
	seg := string(rs[lo:hi])
	locs := floatLitRe.FindAllStringSubmatchIndex(seg, -1)
	if len(locs) != 1 {
		return nil // no literal, or several: which operand to lift is not unambiguous
	}
	ls, le := locs[0][4], locs[0][5]
	lit := seg[ls:le]
	nseg := seg[:ls] + "interval_from_float(" + lit + ")" + seg[le:]
	nlv := string(rs[:lo]) + nseg + string(rs[hi:])
	old := lines[d.Line-1]
	return []cand{{class: "float-to-interval", strategy: fmt.Sprintf("lift Float literal to the exact point interval interval_from_float(%s) (not interval_ulp: no widening is invented)", lit),
		line: d.Line, oldLine: old, newLine: nlv, src: replaceLine(lines, d.Line-1, nlv)}}
}

// genCFL shrinks an FTCS time step by the smallest power of two that satisfies the CFL bound and
// scales `steps` by the same factor so the simulated horizon dt*steps is unchanged. If dt or steps
// is not a plain literal inside the same call the fix is refused (the horizon could not be kept).
func genCFL(lines []string, d Diag) []cand {
	m := cflMsgRe.FindStringSubmatch(d.Message)
	if m == nil || d.Line < 1 || d.Line > len(lines) {
		return nil
	}
	cfl, e1 := strconv.ParseFloat(m[1], 64)
	limit, e2 := strconv.ParseFloat(m[2], 64)
	if e1 != nil || e2 != nil || cfl <= limit || limit <= 0 || math.IsInf(cfl, 0) {
		return nil
	}
	// the call spans from d.Line until its braces/parens balance
	start, end := d.Line-1, d.Line-1
	depth, opened := 0, false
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
	region := strings.Join(lines[start:end+1], "\n")
	dtM, stM := dtRe.FindAllStringSubmatchIndex(region, -1), stepsRe.FindAllStringSubmatchIndex(region, -1)
	if len(dtM) != 1 || len(stM) != 1 {
		return nil
	}
	dtV, ok := parseFloatLit(region[dtM[0][4]:dtM[0][5]])
	steps, err := strconv.ParseInt(region[stM[0][4]:stM[0][5]], 10, 64)
	if !ok || err != nil || dtV <= 0 {
		return nil
	}
	var out []cand
	n := int64(1)
	for float64(n) < cfl/limit && n < 1<<20 {
		n <<= 1
	}
	// n is the minimal power-of-two factor for the CFL number the checker reported. That number now
	// comes from internal/pde/cfl.go, the SAME computation the runtime uses, so n is exact (before
	// the fix the checker said 16 for fixture 13 while run computed 25, and the first candidate
	// failed in the sealed run stage). 2n stays as a lower-ranked fallback only because the
	// message prints the CFL with 4 significant digits; the sealed check+run verification still
	// decides, and the smallest verified shrink wins.
	for i, f := range []int64{n, n * 2} {
		ndt := dtV / float64(f) // exact: dividing by a power of two only changes the exponent
		if ndt == 0 || steps*f > 10_000_000 {
			continue
		}
		dtS := strconv.FormatFloat(ndt, 'f', -1, 64)
		if back, _ := strconv.ParseFloat(dtS, 64); back != ndt {
			continue
		}
		if !strings.ContainsAny(dtS, ".") {
			dtS += ".0"
		}
		// rebuild region (edit the later match first so offsets stay valid)
		type edit struct {
			a, b int
			s    string
		}
		edits := []edit{{dtM[0][4], dtM[0][5], dtS}, {stM[0][4], stM[0][5], strconv.FormatInt(steps*f, 10)}}
		if edits[0].a < edits[1].a {
			edits[0], edits[1] = edits[1], edits[0]
		}
		nr := region
		for _, e := range edits {
			nr = nr[:e.a] + e.s + nr[e.b:]
		}
		nl := append(append(append([]string(nil), lines[:start]...), strings.Split(nr, "\n")...), lines[end+1:]...)
		first := start
		for k := start; k <= end; k++ {
			if lines[k] != nl[k] {
				first = k
				break
			}
		}
		out = append(out, cand{class: "cfl-dt-shrink",
			strategy: fmt.Sprintf("FTCS CFL %.6g > %.6g: shrink dt %s -> %s (/%d) and scale steps %d -> %d so the simulated time dt*steps is unchanged", cfl, limit, strings.TrimSuffix(region[dtM[0][4]:dtM[0][5]], "f"), dtS, f, steps, steps*f),
			line:     first + 1, oldLine: lines[first], newLine: nl[first], src: strings.Join(nl, "\n"), score: 3 - i})
	}
	return out
}
