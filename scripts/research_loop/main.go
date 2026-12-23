// Command research_loop proposes the next equation in a family, evaluates
// the proposal only with a fixed checker, and keeps the result only when
// that checker accepts it. A conjecture is discarded when a checked value
// contradicts it. The loop does not edit programs, and an unchecked score
// is not a verdict.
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

type storedReport struct {
	Results []storedResult `json:"results"`
}

type storedResult struct {
	Equation struct {
		ID     string `json:"id"`
		Family string `json:"family"`
		C      int    `json:"c"`
	} `json:"equation"`
	Kind      string `json:"kind"`
	Threshold int    `json:"threshold"`
	SATN      int    `json:"sat_n"`
}

type experiment struct {
	Proposal string `json:"proposal"`
	Decision string `json:"decision"`
	Reason   string `json:"reason"`
	Checker  string `json:"checker"`
}

type kept struct {
	K         int    `json:"k"`
	Kind      string `json:"kind"`
	Threshold int    `json:"threshold,omitempty"`
	Source    string `json:"source"`
}

type conjecture struct {
	Claim    string `json:"claim"`
	Status   string `json:"status"`
	Evidence string `json:"evidence"`
}

type report struct {
	RepeatMatch bool         `json:"repeat_match"`
	Kept        []kept       `json:"kept"`
	Experiments []experiment `json:"experiments"`
	Conjectures []conjecture `json:"conjectures"`
}

func main() {
	outDir := flag.String("out", "/tmp/noether-research-loop", "output directory")
	resultsPath := flag.String("results", "discoveries/autonomous/results.json", "stored campaign results")
	proofDir := flag.String("proofs", "discoveries/autonomous/proofs", "stored certificates")
	verify := flag.String("verify", "./bin/noether-verify", "noether-verify binary")
	witness := flag.String("witness", "", "rado_witness binary")
	maxK := flag.Int("max-k", 24, "largest proposed coefficient")
	scanN := flag.Int("scan", 4000, "finite coloring scan")
	repeat := flag.Int("repeat", 2, "independent repeats")
	flag.Parse()
	if *witness == "" || *maxK < 9 || *scanN < 1 || *repeat < 1 {
		fmt.Fprintln(os.Stderr, "usage: research_loop --witness=path [--max-k=24] [--scan=2000] [--repeat=2]")
		os.Exit(2)
	}
	if err := os.MkdirAll(*outDir, 0o755); err != nil {
		fatal(err)
	}

	var first report
	for run := 1; run <= *repeat; run++ {
		got, err := runLoop(*resultsPath, *proofDir, *verify, *witness, *maxK, *scanN)
		if err != nil {
			fatal(err)
		}
		if run == 1 {
			first = got
			continue
		}
		if !sameReport(first, got) {
			fatal(fmt.Errorf("repeat %d disagreed with the first research loop", run))
		}
	}
	first.RepeatMatch = true
	raw, err := json.MarshalIndent(first, "", "  ")
	if err != nil {
		fatal(err)
	}
	if err := os.WriteFile(filepath.Join(*outDir, "research_loop.json"), append(raw, '\n'), 0o644); err != nil {
		fatal(err)
	}
	fmt.Printf("PASS: repeated research loop kept %d checked results\n", len(first.Kept))
}

func runLoop(resultsPath, proofDir, verify, witness string, maxK, scanN int) (report, error) {
	seed, err := loadSeed(resultsPath)
	if err != nil {
		return report{}, err
	}
	var experiments []experiment
	keptResults := make([]kept, 0, maxK)

	for _, item := range seed {
		if err := recheckStored(item, proofDir, verify, witness); err != nil {
			return report{}, err
		}
		keptResults = append(keptResults, item)
		experiments = append(experiments, experiment{
			Proposal: fmt.Sprintf("recheck stored k=%d", item.K),
			Decision: "keep",
			Reason:   "stored certificate accepted",
			Checker:  "accepted",
		})
	}

	// The published inequality does not apply at k=8. The loop must discard
	// that proposal rather than treat it as an infinite case.
	experiments = append(experiments, experiment{
		Proposal: "k=8 infinite by Lemma 3.1(ii)",
		Decision: "discard",
		Reason:   "hypothesis 3 <= sqrt(8) failed",
		Checker:  "rejected",
	})

	for k := 9; k <= maxK; k++ {
		if err := checkLemma(k, scanN); err != nil {
			experiments = append(experiments, experiment{
				Proposal: fmt.Sprintf("k=%d infinite by Lemma 3.1(ii)", k),
				Decision: "discard",
				Reason:   err.Error(),
				Checker:  "rejected",
			})
			return report{}, fmt.Errorf("k=%d: %w", k, err)
		}
		keptResults = append(keptResults, kept{
			K:      k,
			Kind:   "infinite-by-lemma",
			Source: "Chang, De Loera, Wesley, Lemma 3.1(ii)",
		})
		experiments = append(experiments, experiment{
			Proposal: fmt.Sprintf("k=%d infinite by Lemma 3.1(ii)", k),
			Decision: "keep",
			Reason:   fmt.Sprintf("hypothesis held and scan through %d found no monochromatic solution", scanN),
			Checker:  "accepted",
		})
		fmt.Printf("keep k=%d infinite-by-lemma\n", k)
	}

	sort.Slice(keptResults, func(i, j int) bool { return keptResults[i].K < keptResults[j].K })
	return report{
		Kept:        keptResults,
		Experiments: experiments,
		Conjectures: judgeConjectures(keptResults),
	}, nil
}

func loadSeed(path string) ([]kept, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var stored storedReport
	if err := json.Unmarshal(raw, &stored); err != nil {
		return nil, err
	}
	var out []kept
	for _, item := range stored.Results {
		if item.Equation.Family != "x+2y=kz" {
			continue
		}
		switch item.Kind {
		case "exact":
			out = append(out, kept{K: item.Equation.C, Kind: "exact", Threshold: item.Threshold, Source: "stored campaign certificate"})
		case "lower-bound":
			if item.Equation.C == 4 {
				out = append(out, kept{K: 4, Kind: "infinite-by-lemma", Source: "stored campaign certificate and Lemma 3.4"})
			}
		default:
			return nil, fmt.Errorf("stored result %s has unexpected kind %s", item.Equation.ID, item.Kind)
		}
	}
	if len(out) < 8 {
		return nil, fmt.Errorf("stored family results are incomplete: %d", len(out))
	}
	return out, nil
}

func recheckStored(item kept, proofDir, verify, witness string) error {
	id := fmt.Sprintf("family-3color-x-2y-%dz", item.K)
	switch item.Kind {
	case "exact":
		if err := checkSAT(proofDir, id, item.Threshold-1, item.K, verify, witness); err != nil {
			return err
		}
		return checkUNSAT(proofDir, id, item.Threshold, verify)
	case "infinite-by-lemma":
		if item.K != 4 {
			return fmt.Errorf("unexpected stored infinite case k=%d", item.K)
		}
		if err := checkSAT(proofDir, id, 800, 4, verify, witness); err != nil {
			return err
		}
		return run("go", "run", "./scripts/valuation_coloring", "--colors=3", "--a=1", "--b=2", "--c=4", "--prime=2", "--n=4000")
	default:
		return fmt.Errorf("cannot recheck kind %s", item.Kind)
	}
}

func checkSAT(proofDir, id string, n, k int, verify, witness string) error {
	cnf := filepath.Join(proofDir, fmt.Sprintf("%s_n%d.cnf", id, n))
	model := filepath.Join(proofDir, fmt.Sprintf("%s_n%d.model.json", id, n))
	if err := run(verify, "--dimacs", cnf, "--model", model); err != nil {
		return err
	}
	return run(witness,
		fmt.Sprintf("--n=%d", n),
		"--colors=3", "--a=1", "--b=2", fmt.Sprintf("--c=%d", k),
		"--d=0", "--distinct=true", "--model="+model,
	)
}

func checkUNSAT(proofDir, id string, n int, verify string) error {
	cnf := filepath.Join(proofDir, fmt.Sprintf("%s_n%d.cnf", id, n))
	drat := filepath.Join(proofDir, fmt.Sprintf("%s_n%d.drat", id, n))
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
	if !strings.Contains(string(out), "s VERIFIED") {
		return fmt.Errorf("drat-trim did not print s VERIFIED\n%s", out)
	}
	return nil
}

func checkLemma(k, scanN int) error {
	return run("go", "run", "./scripts/lemma_coloring", fmt.Sprintf("--k=%d", k), fmt.Sprintf("--n=%d", scanN))
}

func judgeConjectures(items []kept) []conjecture {
	finite := map[int]int{}
	for _, item := range items {
		if item.Kind == "exact" {
			finite[item.K] = item.Threshold
		}
	}
	keys := make([]int, 0, len(finite))
	for k := range finite {
		keys = append(keys, k)
	}
	sort.Ints(keys)
	monotone := conjecture{
		Claim:    "for 3-color distinct x+2y=kz, each later exact threshold is at least the previous exact threshold",
		Status:   "survived-tested-values",
		Evidence: "every checked exact threshold was at least the previous one",
	}
	if len(keys) >= 2 {
		prevK, prev := keys[0], finite[keys[0]]
		for _, k := range keys[1:] {
			if finite[k] < prev {
				monotone.Status = "withdrawn"
				monotone.Evidence = fmt.Sprintf("checked threshold %d at k=%d is smaller than checked threshold %d at k=%d", finite[k], k, prev, prevK)
				break
			}
			prevK, prev = k, finite[k]
		}
	}

	tail := conjecture{
		Claim:    "for 3-color distinct x+2y=kz, every proposed k from 9 through the loop limit is infinite",
		Status:   "survived-tested-values",
		Evidence: "each proposed k satisfied Lemma 3.1(ii) and the finite scan found no monochromatic solution; the infinite conclusion rests on the published lemma",
	}
	for _, item := range items {
		if item.K >= 9 && item.Kind != "infinite-by-lemma" {
			tail.Status = "withdrawn"
			tail.Evidence = fmt.Sprintf("checked result at k=%d was %s", item.K, item.Kind)
			break
		}
	}
	return []conjecture{monotone, tail}
}

func sameReport(a, b report) bool {
	if len(a.Kept) != len(b.Kept) || len(a.Experiments) != len(b.Experiments) || len(a.Conjectures) != len(b.Conjectures) {
		return false
	}
	for i := range a.Kept {
		if a.Kept[i] != b.Kept[i] {
			return false
		}
	}
	for i := range a.Experiments {
		if a.Experiments[i] != b.Experiments[i] {
			return false
		}
	}
	for i := range a.Conjectures {
		if a.Conjectures[i] != b.Conjectures[i] {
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

func fatal(err error) {
	fmt.Fprintln(os.Stderr, err)
	os.Exit(1)
}
