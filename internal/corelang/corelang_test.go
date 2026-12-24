package corelang

import (
	"context"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"noether/internal/vade"
)

const sampleFullNCore = `
// Full Noether-Core specification showcasing discover, evolve, and algebra claims.
workspace "demo_ws"
backend portfolio [kissat, cadical, builtin]
cross_check true

discover wr3_x2y_even {
  equation: x + 2*y + 2*c = z
  colors: 3
  distinct: true
  shifts: 0..4
  max_n: 300
  refute: 42*c + 43 for c >= 0
  lift: auto lean4
  literature: candidate-novel-unconfirmed
}

evolve unexplored_3color {
  seed: 2026
  energy: 90000ms
  initial_energy: 15000ms
  max_organisms: 6
  max_shifts: 5
  max_n: 700
  lift: auto lean4
  skip: [c3_a1_b1_d1_k1_dist0, c3_a1_b1_d1_k1_dist1]
  seed_family: r3_1x_plus_3y_shift1 | x + 3*y + c = z | colors=3 | distinct=false | max_n=700
}

claim brahmagupta_fibonacci : poly_eq {
  (a^2 + b^2)*(c^2 + d^2) == (a*c - b*d)^2 + (a*d + b*c)^2
}

claim sharp_quadratic_sos : sos {
  poly: x^2 + x*y + y^2 - x - y + 1
  lower_bound: 2/3
  vars: [x, y]
  square: 1/4 * (2*x + y - 1)^2
  square: 1/12 * (3*y - 1)^2
}
`

func TestParseCompileAndRoundTripNCore(t *testing.T) {
	prog, err := Parse(sampleFullNCore)
	if err != nil {
		t.Fatalf("Parse failed: %v", err)
	}
	if prog.Workspace != "demo_ws" || prog.Backend != "portfolio" || len(prog.Portfolio) != 3 || !prog.CrossCheck {
		t.Fatalf("unexpected header: %+v", prog)
	}
	if len(prog.Discovers) != 1 || len(prog.Evolves) != 1 || len(prog.Claims) != 2 {
		t.Fatalf("unexpected block counts: d=%d e=%d c=%d", len(prog.Discovers), len(prog.Evolves), len(prog.Claims))
	}

	// Verify round-trip canonical formatting produces identical AST!
	canon, err := TranslateProgram(prog, "ncore")
	if err != nil {
		t.Fatalf("TranslateProgram(ncore) failed: %v", err)
	}
	prog2, err := Parse(canon)
	if err != nil {
		t.Fatalf("Re-parse canonical .ncore failed: %v\nSource:\n%s", err, canon)
	}
	if !reflect.DeepEqual(prog, prog2) {
		t.Fatalf("AST mismatch after round-trip:\norig=%+v\ngot =%+v\ncanon=\n%s", prog, prog2, canon)
	}

	// Verify compiled VADE specs.
	cspec := prog.ToCampaignSpec("test_cmp")
	if len(cspec.Families) != 1 || cspec.Families[0].ShiftStep != 2 || !cspec.Families[0].Distinct || !cspec.AutoLift || !cspec.LeanCheck {
		t.Fatalf("unexpected CampaignSpec: %+v", cspec)
	}
	if len(cspec.SeededConjectures) != 1 || cspec.SeededConjectures[0].Slope != 42 || cspec.SeededConjectures[0].Intercept != 43 {
		t.Fatalf("unexpected SeededConjectures: %+v", cspec.SeededConjectures)
	}
	if len(cspec.AlgebraTasks) != 2 || len(cspec.AlgebraTasks[1].SOSTerms) != 2 {
		t.Fatalf("unexpected AlgebraTasks: %+v", cspec.AlgebraTasks)
	}
	especs := prog.ToEvolveSpecs()
	if len(especs) != 1 || especs[0].TotalEnergyMs != 90000 || len(especs[0].SeedFamilies) != 1 || len(especs[0].SkipSpecies) != 2 {
		t.Fatalf("unexpected EvolveSpecs: %+v", especs)
	}
}

func TestTranslateProgramAllTargets(t *testing.T) {
	prog, err := Parse(sampleFullNCore)
	if err != nil {
		t.Fatal(err)
	}
	en, err := TranslateProgram(prog, "english")
	if err != nil || !strings.Contains(en, "Discover wr3_x2y_even") || !strings.Contains(en, "distinct variables") || !strings.Contains(en, "2 exact rational squares") {
		t.Fatalf("unexpected english translation (err=%v):\n%s", err, en)
	}
	tex, err := TranslateProgram(prog, "latex")
	if err != nil || !strings.Contains(tex, `WR_{3}`) || !strings.Contains(tex, `\ge 0`) || !strings.Contains(tex, `E_{\text{total}} = 90000`) {
		t.Fatalf("unexpected latex translation (err=%v):\n%s", err, tex)
	}
	lean, err := TranslateProgram(prog, "lean4")
	if err != nil || !strings.Contains(lean, "namespace NoetherCoreSpec") || !strings.Contains(lean, "def brahmagupta_fibonacci_statement") {
		t.Fatalf("unexpected lean4 translation (err=%v):\n%s", err, lean)
	}
	js, err := TranslateProgram(prog, "json")
	if err != nil || !strings.Contains(js, `"campaign"`) || !strings.Contains(js, `"evolves"`) || !strings.Contains(js, `"wr3_x2y_even"`) {
		t.Fatalf("unexpected json translation (err=%v):\n%s", err, js)
	}
}

func TestExecuteNCoreEndToEndAndTranslateLedger(t *testing.T) {
	src := `
backend builtin

discover r2_shift_ord {
  equation: x + y + c = z
  colors: 2
  distinct: false
  shifts: 0..3
  max_n: 40
  refute: 4*c + 3 for c >= 0
  lift: none
}

claim diff_squares : poly_eq {
  (x + y)*(x - y) == x^2 - y^2
}

claim freshman_dream : poly_eq {
  (x + y)^3 == x^3 + y^3
}

claim sharp_quad : sos {
  poly: x^2 + x*y + y^2 - x - y + 1
  lower_bound: 2/3
  vars: [x, y]
  square: 1/4 * (2*x + y - 1)^2
  square: 1/12 * (3*y - 1)^2
}
`
	prog, err := Parse(src)
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	sum, err := vade.RunCampaign(context.Background(), prog.ToCampaignSpec("ncore_e2e"), dir, nil)
	if err != nil {
		t.Fatalf("RunCampaign from .ncore failed: %v", err)
	}
	want := map[int]int{0: 5, 1: 9, 2: 13, 3: 17}
	for c, w := range want {
		if sum.Results["r2_shift_ord"][c] != w {
			t.Fatalf("r2_shift_ord shift %d: got %d want %d", c, sum.Results["r2_shift_ord"][c], w)
		}
	}
	if sum.AlgebraProved != 2 || sum.AlgebraRefuted != 1 {
		t.Fatalf("unexpected algebra results: proved=%d refuted=%d", sum.AlgebraProved, sum.AlgebraRefuted)
	}

	ledgerPath := filepath.Join(dir, "ledger.jsonl")
	en, err := TranslateLedger(ledgerPath, "english")
	if err != nil {
		t.Fatalf("TranslateLedger(english) failed: %v", err)
	}
	if !strings.Contains(en, "[PROVED]") || !strings.Contains(en, "[REFUTED]") || !strings.Contains(en, "diff_squares") || !strings.Contains(en, "freshman_dream") {
		t.Fatalf("unexpected ledger english translation:\n%s", en)
	}
	tex, err := TranslateLedger(ledgerPath, "latex")
	if err != nil || !strings.Contains(tex, `\textbf{PROVED}`) || !strings.Contains(tex, `\textbf{REFUTED}`) {
		t.Fatalf("unexpected ledger latex translation (err=%v):\n%s", err, tex)
	}
	nc, err := TranslateLedger(ledgerPath, "ncore")
	if err != nil || !strings.Contains(nc, "[PROVED] claim diff_squares") {
		t.Fatalf("unexpected ledger ncore translation (err=%v):\n%s", err, nc)
	}
}

func TestV7NCoreRoundTripAndTranslate(t *testing.T) {
	src := `
workspace "v7_ws"
backend adaptive
cross_check true

discover_ramsey ramsey_r33 {
  r: 3
  s: 3
  max_n: 10
  literature: verified-combinatorics
}

discover_vdw vdw_2_3 {
  colors: 2
  k: 3
  max_n: 15
}

discover_vdw vdw_asym {
  ks: [3, 4]
  max_n: 25
}

claim quartic_auto : sos_synth {
  poly: x^4 - 4*x^3 + 6*x^2 - 4*x + 5
  lower_bound: auto
  vars: [x]
}
`
	prog, err := Parse(src)
	if err != nil {
		t.Fatalf("Parse v7 failed: %v", err)
	}
	if prog.Backend != "adaptive" || len(prog.Combinatorials) != 3 || len(prog.Claims) != 1 {
		t.Fatalf("unexpected v7 AST: %+v", prog)
	}
	canon, err := TranslateProgram(prog, "ncore")
	if err != nil {
		t.Fatalf("TranslateProgram(ncore) failed: %v", err)
	}
	prog2, err := Parse(canon)
	if err != nil {
		t.Fatalf("re-parse canonical v7 .ncore failed: %v\n%s", err, canon)
	}
	if !reflect.DeepEqual(prog, prog2) {
		t.Fatalf("v7 round-trip AST mismatch:\norig=%+v\ngot =%+v", prog, prog2)
	}
	cspec := prog.ToCampaignSpec("v7_test")
	if !cspec.AdaptiveTier || len(cspec.CombinatorialTasks) != 3 || cspec.AlgebraTasks[0].Kind != "sos_synth" {
		t.Fatalf("unexpected compiled CampaignSpec: %+v", cspec)
	}
	for _, target := range []string{"english", "latex", "lean4", "json"} {
		out, terr := TranslateProgram(prog, target)
		if terr != nil || strings.TrimSpace(out) == "" {
			t.Fatalf("TranslateProgram(%s) failed: %v", target, terr)
		}
	}
}
