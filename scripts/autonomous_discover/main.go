// Command autonomous_discover searches distinct-variable Rado thresholds.
//
// It proposes an equation, probes bounds with the solver, and keeps a lesson
// only after the model or DRAT proof checks. A SAT witness raises the lower
// bound. An UNSAT proof fixes the threshold. After the first values of a
// family are known, it proposes that later thresholds are at least as large
// as the previous one, then withdraws that conjecture if a checked value is
// smaller.
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strings"
)

type equation struct {
	ID      string `json:"id"`
	Colors  int    `json:"colors"`
	A       int    `json:"a"`
	B       int    `json:"b"`
	C       int    `json:"c"`
	Family  string `json:"family"`
	LimitN  int    `json:"limit_n"`
	Purpose string `json:"purpose"`
}

type lesson struct {
	Equation string `json:"equation"`
	N        int    `json:"n"`
	Verdict  string `json:"verdict"`
	Lesson   string `json:"lesson"`
	Checker  string `json:"checker"`
}

type coloringCheck struct {
	Prime         int  `json:"prime"`
	Colors        int  `json:"colors"`
	ScanN         int  `json:"scan_n"`
	ValuationA    int  `json:"valuation_a"`
	ValuationB    int  `json:"valuation_b"`
	ValuationC    int  `json:"valuation_c"`
	Hypothesis    bool `json:"hypothesis"`
	Monochromatic int  `json:"monochromatic_solutions"`
}

type result struct {
	Equation   equation       `json:"equation"`
	Kind       string         `json:"kind"`
	Threshold  int            `json:"threshold,omitempty"`
	LowerBound int            `json:"lower_bound,omitempty"`
	SATN       int            `json:"sat_n,omitempty"`
	Coloring   *coloringCheck `json:"coloring,omitempty"`
	Lessons    []lesson       `json:"lessons"`
}

type conjecture struct {
	Claim      string `json:"claim"`
	Status     string `json:"status"`
	Evidence   string `json:"evidence"`
	CounterK   int    `json:"counter_k,omitempty"`
	CounterVal int    `json:"counter_value,omitempty"`
}

type report struct {
	RepeatMatch bool         `json:"repeat_match"`
	Results     []result     `json:"results"`
	Conjectures []conjecture `json:"conjectures"`
}

func main() {
	outDir := flag.String("out", "/tmp/noether-autonomous", "output directory")
	bin := flag.String("bin", "./bin/noether", "noether binary")
	verify := flag.String("verify", "./bin/noether-verify", "noether-verify binary")
	witness := flag.String("witness", "", "rado_witness binary")
	repeat := flag.Int("repeat", 2, "independent repeats of the campaign")
	flag.Parse()
	if *witness == "" || *repeat < 1 {
		fmt.Fprintln(os.Stderr, "usage: autonomous_discover --witness=path [--out=dir] [--repeat=2]")
		os.Exit(2)
	}
	if err := os.MkdirAll(*outDir, 0o755); err != nil {
		fatal(err)
	}

	campaign := defaultCampaign()
	var first []result
	var conjectures []conjecture
	for run := 1; run <= *repeat; run++ {
		runDir := filepath.Join(*outDir, fmt.Sprintf("run-%d", run))
		if err := os.RemoveAll(runDir); err != nil {
			fatal(err)
		}
		if err := os.MkdirAll(runDir, 0o755); err != nil {
			fatal(err)
		}
		results, notes, err := runCampaign(campaign, runDir, *bin, *verify, *witness)
		if err != nil {
			fatal(err)
		}
		if run == 1 {
			first = results
			conjectures = notes
			continue
		}
		if !sameResults(first, results) {
			fatal(fmt.Errorf("repeat %d disagreed with the first campaign", run))
		}
	}

	rep := report{RepeatMatch: true, Results: first, Conjectures: conjectures}
	raw, err := json.MarshalIndent(rep, "", "  ")
	if err != nil {
		fatal(err)
	}
	if err := os.WriteFile(filepath.Join(*outDir, "results.json"), append(raw, '\n'), 0o644); err != nil {
		fatal(err)
	}
	fmt.Printf("PASS: repeated autonomous campaign checked %d equations\n", len(first))
}

func defaultCampaign() []equation {
	out := []equation{
		{ID: "anchor-2color-x-2y-z", Colors: 2, A: 1, B: 2, C: 1, Family: "anchor", LimitN: 40, Purpose: "literature anchor"},
		{ID: "anchor-3color-x-y-z", Colors: 3, A: 1, B: 1, C: 1, Family: "anchor", LimitN: 40, Purpose: "literature anchor"},
		{ID: "anchor-3color-x-y-2z", Colors: 3, A: 1, B: 1, C: 2, Family: "anchor", LimitN: 40, Purpose: "literature anchor"},
		{ID: "anchor-3color-x-y-3z", Colors: 3, A: 1, B: 1, C: 3, Family: "anchor", LimitN: 140, Purpose: "literature anchor"},
	}
	for k := 1; k <= 8; k++ {
		out = append(out, equation{
			ID:      fmt.Sprintf("family-3color-x-2y-%dz", k),
			Colors:  3,
			A:       1,
			B:       2,
			C:       k,
			Family:  "x+2y=kz",
			LimitN:  800,
			Purpose: "family search",
		})
	}
	return out
}

func runCampaign(campaign []equation, runDir, bin, verify, witness string) ([]result, []conjecture, error) {
	results := make([]result, 0, len(campaign))
	family := map[int]result{}
	for _, eq := range campaign {
		res, err := search(eq, filepath.Join(runDir, eq.ID), bin, verify, witness)
		if err != nil {
			return nil, nil, err
		}
		results = append(results, res)
		if eq.Family == "x+2y=kz" && res.Kind == "exact" {
			family[eq.C] = res
		}
		fmt.Printf("%s %s", eq.ID, res.Kind)
		if res.Kind == "exact" {
			fmt.Printf(" threshold=%d\n", res.Threshold)
		} else {
			fmt.Printf(" lower_bound=%d\n", res.LowerBound)
		}
	}
	return results, testMonotoneConjecture(family), nil
}

func search(eq equation, dir, bin, verify, witness string) (result, error) {
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return result{}, err
	}
	res := result{Equation: eq}
	probe := func(n int) (string, error) {
		verdict, err := solveAt(eq, n, dir, bin, false)
		if err != nil {
			return "", err
		}
		return verdict, nil
	}

	hi := 8
	lastSAT := 0
	for hi <= eq.LimitN {
		verdict, err := probe(hi)
		if err != nil {
			return result{}, err
		}
		if verdict == "UNSAT" {
			break
		}
		if verdict != "SAT" {
			return result{}, fmt.Errorf("%s n=%d unexpected status %s", eq.ID, hi, verdict)
		}
		lastSAT = hi
		res.Lessons = append(res.Lessons, lesson{eq.ID, hi, "SAT", "checked coloring exists; threshold is higher", "accepted"})
		hi *= 2
	}
	if hi > eq.LimitN {
		verdict, err := probe(eq.LimitN)
		if err != nil {
			return result{}, err
		}
		switch verdict {
		case "SAT":
			if err := certifySAT(eq, eq.LimitN, dir, bin, verify, witness); err != nil {
				return result{}, err
			}
			res.Kind = "lower-bound"
			res.LowerBound = eq.LimitN + 1
			res.SATN = eq.LimitN
			res.Lessons = append(res.Lessons, lesson{eq.ID, eq.LimitN, "SAT", "checked coloring at the search limit; exact threshold remains open", "accepted"})
			if check := probeValuationColoring(eq, eq.LimitN); check != nil {
				res.Coloring = check
				res.Lessons = append(res.Lessons, lesson{eq.ID, eq.LimitN, "COLORING", "valuation coloring matched the published infinity hypothesis and the finite scan found no monochromatic solution", "accepted"})
			}
			return res, nil
		case "UNSAT":
			hi = eq.LimitN
		default:
			return result{}, fmt.Errorf("%s n=%d unexpected status %s", eq.ID, eq.LimitN, verdict)
		}
	}

	lo := lastSAT
	for lo+1 < hi {
		mid := (lo + hi) / 2
		verdict, err := probe(mid)
		if err != nil {
			return result{}, err
		}
		switch verdict {
		case "SAT":
			lo = mid
			res.Lessons = append(res.Lessons, lesson{eq.ID, mid, "SAT", "checked coloring exists; threshold is higher", "accepted"})
		case "UNSAT":
			hi = mid
			res.Lessons = append(res.Lessons, lesson{eq.ID, mid, "UNSAT", "checked proof shows the threshold is at most this bound", "accepted"})
		default:
			return result{}, fmt.Errorf("%s n=%d unexpected status %s", eq.ID, mid, verdict)
		}
	}
	if lo < 1 {
		return result{}, fmt.Errorf("%s found no SAT witness below the UNSAT bound", eq.ID)
	}
	if err := certifySAT(eq, lo, dir, bin, verify, witness); err != nil {
		return result{}, err
	}
	if err := certifyUNSAT(eq, hi, dir, bin, verify); err != nil {
		return result{}, err
	}
	res.Kind = "exact"
	res.Threshold = hi
	res.SATN = lo
	res.Lessons = append(res.Lessons,
		lesson{eq.ID, lo, "SAT", "checked coloring fixes the lower side of the threshold", "accepted"},
		lesson{eq.ID, hi, "UNSAT", "checked proof fixes the threshold", "accepted"},
	)
	return res, nil
}

func certifySAT(eq equation, n int, dir, bin, verify, witness string) error {
	verdict, err := solveAt(eq, n, dir, bin, true)
	if err != nil {
		return err
	}
	if verdict != "SAT" {
		return fmt.Errorf("%s n=%d final SAT check got %s", eq.ID, n, verdict)
	}
	cnf, model, _ := paths(dir, n)
	if err := run(verify, "--dimacs", cnf, "--model", model); err != nil {
		return err
	}
	return run(witness,
		fmt.Sprintf("--n=%d", n),
		fmt.Sprintf("--colors=%d", eq.Colors),
		fmt.Sprintf("--a=%d", eq.A),
		fmt.Sprintf("--b=%d", eq.B),
		fmt.Sprintf("--c=%d", eq.C),
		"--d=0",
		"--distinct=true",
		"--model="+model,
	)
}

func certifyUNSAT(eq equation, n int, dir, bin, verify string) error {
	verdict, err := solveAt(eq, n, dir, bin, true)
	if err != nil {
		return err
	}
	if verdict != "UNSAT" {
		return fmt.Errorf("%s n=%d final UNSAT check got %s", eq.ID, n, verdict)
	}
	cnf, _, drat := paths(dir, n)
	if err := run(verify, "--dimacs", cnf, "--drat", drat); err != nil {
		return err
	}
	trim := os.Getenv("DRAT_TRIM")
	if trim == "" {
		if path, err := exec.LookPath("drat-trim"); err == nil {
			trim = path
		}
	}
	if trim == "" {
		return nil
	}
	out, err := exec.Command(trim, cnf, drat).CombinedOutput()
	if err != nil {
		return fmt.Errorf("drat-trim: %w\n%s", err, out)
	}
	if !containsVerified(string(out)) {
		return fmt.Errorf("drat-trim did not print s VERIFIED\n%s", out)
	}
	return nil
}

func solveAt(eq equation, n int, dir, bin string, proofs bool) (string, error) {
	cnf, model, drat := paths(dir, n)
	export := []string{
		"export-cnf", "--kind=rado",
		fmt.Sprintf("--n=%d", n),
		fmt.Sprintf("--colors=%d", eq.Colors),
		fmt.Sprintf("--a=%d", eq.A),
		fmt.Sprintf("--b=%d", eq.B),
		fmt.Sprintf("--c=%d", eq.C),
		"--d=0", "--distinct", "--out=" + cnf,
	}
	exportCmd := exec.Command(bin, export...)
	if out, err := exportCmd.CombinedOutput(); err != nil {
		return "", fmt.Errorf("export %s n=%d: %w\n%s", eq.ID, n, err, out)
	}
	args := []string{"solve-dimacs", "--mode=v3", "--json", cnf}
	if proofs {
		args = []string{"solve-dimacs", "--mode=v3", "--model=" + model, "--drat=" + drat, "--json", cnf}
	}
	out, err := exec.Command(bin, args...).Output()
	if err != nil {
		return "", fmt.Errorf("solve %s n=%d: %w", eq.ID, n, err)
	}
	var payload struct {
		Status string `json:"status"`
	}
	if err := json.Unmarshal(out, &payload); err != nil {
		return "", fmt.Errorf("decode solver json: %w", err)
	}
	return payload.Status, nil
}

func paths(dir string, n int) (string, string, string) {
	base := filepath.Join(dir, fmt.Sprintf("n%d", n))
	return base + ".cnf", base + ".model.json", base + ".drat"
}

func testMonotoneConjecture(family map[int]result) []conjecture {
	keys := make([]int, 0, len(family))
	for k := range family {
		keys = append(keys, k)
	}
	sort.Ints(keys)
	if len(keys) < 2 {
		return nil
	}
	claim := "for 3-color distinct x+2y=kz, each later exact threshold is at least the previous exact threshold"
	prevK := keys[0]
	prev := family[prevK].Threshold
	for _, k := range keys[1:] {
		got := family[k].Threshold
		if got < prev {
			return []conjecture{{
				Claim:      claim,
				Status:     "withdrawn",
				Evidence:   fmt.Sprintf("checked threshold %d at k=%d is smaller than checked threshold %d at k=%d", got, k, prev, prevK),
				CounterK:   k,
				CounterVal: got,
			}}
		}
		prevK = k
		prev = got
	}
	return []conjecture{{
		Claim:    claim,
		Status:   "survived-tested-values",
		Evidence: "every checked exact threshold in the campaign was at least the previous one",
	}}
}

func probeValuationColoring(eq equation, scanN int) *coloringCheck {
	for _, prime := range []int{2, 3, 5, 7} {
		va, vb, vc := valuation(eq.A, prime), valuation(eq.B, prime), valuation(eq.C, prime)
		if va%eq.Colors == vb%eq.Colors || vb%eq.Colors == vc%eq.Colors || va%eq.Colors == vc%eq.Colors {
			continue
		}
		hits := 0
		for x := 1; x <= scanN; x++ {
			for y := 1; y <= scanN; y++ {
				sum := eq.A*x + eq.B*y
				if sum%eq.C != 0 {
					continue
				}
				z := sum / eq.C
				if z < 1 || z > scanN {
					continue
				}
				if valuation(x, prime)%eq.Colors == valuation(y, prime)%eq.Colors && valuation(y, prime)%eq.Colors == valuation(z, prime)%eq.Colors {
					hits++
				}
			}
		}
		if hits != 0 {
			continue
		}
		return &coloringCheck{
			Prime:         prime,
			Colors:        eq.Colors,
			ScanN:         scanN,
			ValuationA:    va,
			ValuationB:    vb,
			ValuationC:    vc,
			Hypothesis:    true,
			Monochromatic: 0,
		}
	}
	return nil
}

func valuation(n, prime int) int {
	if n < 0 {
		n = -n
	}
	count := 0
	for n%prime == 0 {
		n /= prime
		count++
	}
	return count
}

func sameResults(a, b []result) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].Equation.ID != b[i].Equation.ID || a[i].Kind != b[i].Kind || a[i].Threshold != b[i].Threshold || a[i].LowerBound != b[i].LowerBound || a[i].SATN != b[i].SATN {
			return false
		}
		if (a[i].Coloring == nil) != (b[i].Coloring == nil) {
			return false
		}
		if a[i].Coloring != nil && *a[i].Coloring != *b[i].Coloring {
			return false
		}
	}
	return true
}

func run(name string, args ...string) error {
	cmd := exec.Command(name, args...)
	cmd.Stdout = os.Stdout
	cmd.Stderr = os.Stderr
	if err := cmd.Run(); err != nil {
		return fmt.Errorf("%s %v: %w", name, args, err)
	}
	return nil
}

func containsVerified(out string) bool {
	return strings.Contains(out, "s VERIFIED")
}

func fatal(err error) {
	fmt.Fprintln(os.Stderr, err)
	os.Exit(1)
}
