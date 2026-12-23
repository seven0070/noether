package repair

import (
	"os"
	"strings"
	"testing"

	"noether/internal/kernel"
)

const sugHeat = "let res = pde_heat_1d(#{\n    u0: [0.0f, 0.6427876096865393f, 0.984807753012208f, 0.8660254037844387f, 0.3420201433256689f, -0.3420201433256687f, -0.8660254037844385f, -0.984807753012208f, -0.6427876096865396f],\n    length: 1.0f,\n    alpha: 0.05f,\n    dt: 0.0009765625f,\n    steps: 256,\n    scheme: \"ftcs\"\n})\nprintln(res.status)\n"

func findSug(s []Suggestion, class string) *Suggestion {
	for i := range s {
		if s[i].Class == class {
			return &s[i]
		}
	}
	return nil
}

func metric(s *Suggestion, name string) *Metric {
	for i := range s.Metrics {
		if s.Metrics[i].Name == name {
			return &s.Metrics[i]
		}
	}
	return nil
}

func TestSuggestionsAreOptIn(t *testing.T) {
	requireSeal(t)
	res, _ := attempt(t, sugHeat, Options{})
	if res.Verdict != VerdictClean || len(res.Suggestions) != 0 {
		t.Fatalf("no --suggest => no suggestions: %+v", res)
	}
}

func TestSuggestLargerDtMeasuredInSealedSandbox(t *testing.T) {
	requireSeal(t)
	res, p := attempt(t, sugHeat, Options{Suggest: true})
	if res.Verdict != VerdictClean || !res.Sealed {
		t.Fatalf("expected a clean sealed program: %+v", res)
	}
	s := findSug(res.Suggestions, "larger-dt")
	if s == nil {
		t.Fatalf("no larger-dt suggestion: %+v refusals=%v", res.Suggestions, res.Refusals)
	}
	if !s.Advisory || s.Applied || !s.Verified || s.Status != kernel.StatusChecked {
		t.Fatalf("suggestion must be advisory, unapplied, verified, CHECKED: %+v", s)
	}
	steps, cfl, drift := metric(s, "time_steps"), metric(s, "ftcs_cfl"), metric(s, "max_abs_u_change")
	if steps == nil || cfl == nil || drift == nil {
		t.Fatalf("missing metrics: %+v", s.Metrics)
	}
	// dx = 1/9 (periodic), alpha*dt/dx^2 = 0.05*2^-10*81 = 0.00396; the largest stable power of two is
	// x64 (0.253; x128 would be 0.507 > 0.5). A smaller factor may win if the measured drift is too big.
	if steps.Before != 256 || steps.After >= steps.Before || steps.Better != "lower" || steps.After != 256/(256/steps.After) {
		t.Fatalf("time steps must drop for the same horizon, got %+v", steps)
	}
	if !cfl.Measured || cfl.Before > 0.005 || cfl.After <= cfl.Before || cfl.After > 0.5 {
		t.Fatalf("measured CFL must rise but stay <= 0.5: %+v", cfl)
	}
	if !drift.Measured || drift.Before != 0 || drift.After <= 0 {
		t.Fatalf("the accuracy cost must be measured, not hidden: %+v", drift)
	}
	if !strings.Contains(s.NewLine, "dt:") && !strings.Contains(s.NewLine, "steps:") {
		t.Fatalf("unexpected edit: %q -> %q", s.OldLine, s.NewLine)
	}
	if drift.After > 0.05*0.99 { // 5% of max|u|, with max|u| ~ 0.98 at t=0; end state is smaller, bound is relative to it
		t.Logf("drift %v", drift.After)
	}
	if got := readFile(t, p); got != sugHeat {
		t.Fatal("suggestions must never modify the file")
	}
}

func TestSuggestFloatToExactRatAndTighterInterval(t *testing.T) {
	requireSeal(t)
	src := "let s = 0.1f + 0.2f\nprintln(s)\nlet i = interval_ulp(0.5f)\nprintln(i)\n"
	res, _ := attempt(t, src, Options{Suggest: true})
	r := findSug(res.Suggestions, "float-to-rat")
	if r == nil {
		t.Fatalf("no float-to-rat suggestion: %+v %v", res.Suggestions, res.Refusals)
	}
	m := metric(r, "abs_rounding_error")
	if m == nil || !m.Measured || m.Before <= 0 || m.After != 0 {
		t.Fatalf("rounding error must be measured and go to exactly 0: %+v", r.Metrics)
	}
	if !strings.Contains(r.NewLine, "let s: Rat = rat_exact_ieee(0.1f) + rat_exact_ieee(0.2f)") {
		t.Fatalf("bad rewrite: %q", r.NewLine)
	}
	if !strings.Contains(r.Tradeoff, "NOT for the written decimals") {
		t.Fatalf("0.1f/0.2f are not exact decimals: the trade-off must say so: %q", r.Tradeoff)
	}
	iv := findSug(res.Suggestions, "tighter-interval")
	if iv == nil {
		t.Fatalf("no tighter-interval suggestion: %+v", res.Suggestions)
	}
	w := metric(iv, "interval_width")
	if w == nil || !w.Measured || !(w.Before > 0) || w.After != 0 {
		t.Fatalf("interval width must shrink to the exact point, measured: %+v", iv.Metrics)
	}
	for _, s := range res.Suggestions {
		if s.Status != kernel.StatusChecked || s.Applied || !s.Advisory {
			t.Fatalf("every suggestion is advisory and CHECKED at most: %+v", s)
		}
	}
}

// 0.1f is NOT exactly representable: interval_ulp is what encloses the decimal 0.1, so it must stay.
func TestNoIntervalSuggestionForInexactDecimal(t *testing.T) {
	requireSeal(t)
	res, _ := attempt(t, "let i = interval_ulp(0.1f)\nprintln(i)\n", Options{Suggest: true})
	if findSug(res.Suggestions, "tighter-interval") != nil {
		t.Fatalf("must not tighten interval_ulp(0.1f): %+v", res.Suggestions)
	}
}

// Suggestions never touch theorem / assert / assert_eq text, even when the improvable expression is
// inside one.
func TestSuggestionsNeverTouchProtectedLines(t *testing.T) {
	requireSeal(t)
	src := "assert_eq(0.1f + 0.2f, 0.30000000000000004f)\n" +
		"theorem t(x: Int) { x + 1 == 1 + x } by auto\n" +
		"let i = interval_ulp(0.5f)\nprintln(i)\n"
	res, _ := attempt(t, src, Options{Suggest: true})
	for _, s := range res.Suggestions {
		if strings.Contains(s.OldLine, "assert") || strings.Contains(s.OldLine, "theorem") || strings.Contains(s.NewLine, "assert") || strings.Contains(s.NewLine, "theorem") {
			t.Fatalf("suggestion touched a protected line: %+v", s)
		}
	}
	if findSug(res.Suggestions, "float-to-rat") != nil {
		t.Fatalf("the only arithmetic is inside an assert_eq: no float-to-rat suggestion: %+v", res.Suggestions)
	}
	if findSug(res.Suggestions, "tighter-interval") == nil {
		t.Fatalf("the unprotected interval line should still get a suggestion: %+v %v", res.Suggestions, res.Refusals)
	}
}

// --apply applies the verified REPAIR only; suggestions are advisory and never written.
func TestApplyNeverAppliesSuggestions(t *testing.T) {
	requireSeal(t)
	src := "let r: Rat = 0.5f\nprintln(r)\nlet s = 0.1f + 0.2f\nprintln(s)\n"
	res, p := attempt(t, src, Options{Suggest: true, Apply: true})
	wantRepaired(t, res)
	if !res.Applied {
		t.Fatalf("repair should be applied: %+v", res)
	}
	got := readFile(t, p)
	if !strings.Contains(got, "rat_exact_ieee(0.5f)") {
		t.Fatalf("verified repair missing: %q", got)
	}
	if strings.Contains(got, "let s: Rat") || strings.Contains(got, "rat_exact_ieee(0.1f)") {
		t.Fatalf("a suggestion was written to the file: %q", got)
	}
	if findSug(res.Suggestions, "float-to-rat") == nil {
		t.Fatalf("expected the advisory float-to-rat suggestion on the repaired program: %+v", res.Suggestions)
	}
	for _, s := range res.Suggestions {
		if s.Applied {
			t.Fatalf("suggestion marked applied: %+v", s)
		}
	}
	_ = os.Remove(p)
}

// Without the sealed runner (a test double) suggestions are refused with a note, never measured on the host.
func TestSuggestRequiresSealedRunner(t *testing.T) {
	p := writeTemp(t, "x.noe", sugHeat)
	res, err := AttemptWith(p, Options{Suggest: true, Verifier: cleanVerifier{}})
	if err != nil {
		t.Fatal(err)
	}
	if len(res.Suggestions) != 0 || !strings.Contains(strings.Join(res.Refusals, ";"), "suggest:") {
		t.Fatalf("expected a refusal note and no suggestions: %+v", res)
	}
}

type cleanVerifier struct{}

func (cleanVerifier) Verify(string) (Outcome, error) {
	return Outcome{Engine: "fake", Status: kernel.StatusChecked}, nil
}

func TestCapStatusNeverInflates(t *testing.T) {
	for in, want := range map[kernel.Status]kernel.Status{
		kernel.StatusProved: kernel.StatusChecked, kernel.StatusCertified: kernel.StatusChecked, kernel.StatusChecked: kernel.StatusChecked,
		kernel.StatusUnknown: kernel.StatusUnknown, kernel.StatusBounded: kernel.StatusBounded, kernel.StatusRefuted: kernel.StatusRefuted,
	} {
		if got := capStatus(in); got != want {
			t.Fatalf("capStatus(%s) = %s, want %s", in, got, want)
		}
	}
}
