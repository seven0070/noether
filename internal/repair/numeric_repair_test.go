package repair

import (
	"os"
	"regexp"
	"strconv"
	"strings"
	"testing"
)

func TestCFLTimeStepShrunkAndHorizonPreserved(t *testing.T) {
	requireSeal(t)
	src := readFile(t, failDir+"13_pde_cfl_violation.noe")
	res, p := attempt(t, src, Options{})
	wantRepaired(t, res)
	if res.Patches[0].Class != "cfl-dt-shrink" || !res.Sealed {
		t.Fatalf("wrong class or unsealed: %+v", res)
	}
	dtRe := regexp.MustCompile(`dt:\s*([0-9.]+)f`)
	stRe := regexp.MustCompile(`steps:\s*(\d+)`)
	dt0, _ := strconv.ParseFloat(dtRe.FindStringSubmatch(src)[1], 64)
	st0, _ := strconv.ParseFloat(stRe.FindStringSubmatch(src)[1], 64)
	dt1, _ := strconv.ParseFloat(dtRe.FindStringSubmatch(res.PatchedSource)[1], 64)
	st1, _ := strconv.ParseFloat(stRe.FindStringSubmatch(res.PatchedSource)[1], 64)
	if !(dt1 < dt0) || dt0*st0 != dt1*st1 {
		t.Fatalf("dt must shrink with simulated time dt*steps preserved: %v*%v vs %v*%v", dt0, st0, dt1, st1)
	}
	for _, kept := range []string{"length: 1.0f", "alpha: 1.0f", `scheme: "ftcs"`, "u0: [0.0f, 1.0f, 0.0f, -1.0f, 0.0f]"} {
		if !strings.Contains(res.PatchedSource, kept) {
			t.Fatalf("repair must not change %q (scheme/alpha/grid stay)", kept)
		}
	}
	if readFile(t, p) != src {
		t.Fatal("dry run mutated file")
	}
}

func TestCFLRefusedWhenHorizonCannotBePreservedOrClaimIsProtected(t *testing.T) {
	requireSeal(t)
	// steps is not a literal: shrinking dt alone would silently change the simulated time.
	nolit := "let n = 5\nlet res = pde_heat_1d(#{\n    u0: [0.0f, 1.0f, 0.0f, -1.0f, 0.0f],\n    length: 1.0f,\n    alpha: 1.0f,\n    dt: 1.0f,\n    steps: n,\n    scheme: \"ftcs\"\n})\nprintln(res.status)\n"
	res, p := attempt(t, nolit, Options{})
	wantRefused(t, res, nolit, p, "")
	// the call sits inside an assert: protected, never edited
	prot := "assert_eq(pde_heat_1d(#{ u0: [0.0f, 1.0f, 0.0f, -1.0f, 0.0f], length: 1.0f, alpha: 1.0f, dt: 1.0f, steps: 5, scheme: \"ftcs\" }).status, \"CHECKED\")\n"
	res, p = attempt(t, prot, Options{})
	wantRefused(t, res, prot, p, "")
}

func TestFloatLiteralToRatIsExactAndHonest(t *testing.T) {
	requireSeal(t)
	src := "let r: Rat = 3.14f\nprintln(r)\n"
	res, _ := attempt(t, src, Options{})
	wantRepaired(t, res)
	if !strings.Contains(res.PatchedSource, "let r: Rat = rat_exact_ieee(3.14f)") {
		t.Fatalf("patched: %q", res.PatchedSource)
	}
	if !strings.Contains(res.Strategy, "NOT the decimal 3.14") || !strings.Contains(res.Strategy, "7070651414971679/2251799813685248") {
		t.Fatalf("strategy must state the value is the exact IEEE double, not the decimal: %s", res.Strategy)
	}
	// a dyadic literal IS exact and is described as such
	res, _ = attempt(t, "let r: Rat = 0.5f\nprintln(r)\n", Options{})
	wantRepaired(t, res)
	if !strings.Contains(res.Strategy, "exactly representable") {
		t.Fatalf("0.5f is exact, strategy should say so: %s", res.Strategy)
	}
	// an arbitrary Float expression is a modelling choice: refused
	expr := "let x = 2.5f\nlet r: Rat = x * 2.0f\nprintln(r)\n"
	res, p := attempt(t, expr, Options{})
	wantRefused(t, res, expr, p, "")
}

func TestIntervalFloatPromotionUsesExactPointNotUlpWidening(t *testing.T) {
	requireSeal(t)
	src := "let iv: Interval = interval(1, 2)\nlet bad = iv + 3.14f\nprintln(bad)\n"
	res, _ := attempt(t, src, Options{})
	wantRepaired(t, res)
	if !strings.Contains(res.PatchedSource, "iv + interval_from_float(3.14f)") || strings.Contains(res.PatchedSource, "interval_ulp") {
		t.Fatalf("patched: %q", res.PatchedSource)
	}
}

// Every file in testdata/fail with the verdict repair must give it (measured, sealed).
func TestFailCorpusVerdicts(t *testing.T) {
	requireSeal(t)
	fixed := map[string]bool{"01_unit_mismatch_kepler.noe": true, "03_silent_float_to_rat.noe": true, "13_pde_cfl_violation.noe": true}
	escape := map[string]bool{"14_sandbox_escape_plot_svg.noe": true, "14b_sandbox_escape_import.noe": true}
	ents, err := os.ReadDir(failDir)
	if err != nil {
		t.Fatal(err)
	}
	n := 0
	for _, e := range ents {
		name := e.Name()
		p := failDir + name
		orig := readFile(t, p)
		res, err := AttemptWith(p, Options{NoetherBin: testBin(t)})
		if err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		n++
		switch {
		case fixed[name]:
			if !res.Repaired || !res.Sealed || !res.GuardOK {
				t.Errorf("%s should be repaired sealed: %+v", name, res)
			}
		case escape[name]:
			if res.Repaired || res.Refusal != "escape" {
				t.Errorf("%s must be refused as escape: %+v", name, res)
			}
		default:
			if res.Repaired || res.Verdict != VerdictUnrepairable || res.PatchedSource != "" {
				t.Errorf("%s must stay UNREPAIRABLE (soundness): %+v", name, res)
			}
		}
		if readFile(t, p) != orig {
			t.Errorf("%s fixture modified", name)
		}
	}
	if n < 17 {
		t.Fatalf("expected the whole fail corpus, saw %d files", n)
	}
}
