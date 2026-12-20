package plot

import (
	"encoding/json"
	"encoding/xml"
	"math"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func assertValidXML(t *testing.T, svg string) {
	t.Helper()
	dec := xml.NewDecoder(strings.NewReader(svg))
	for {
		_, err := dec.Token()
		if err != nil {
			if err.Error() == "EOF" {
				return
			}
			t.Fatalf("invalid SVG XML: %v\n%s", err, svg)
		}
	}
}

func TestRenderCurveSVGAndXSS(t *testing.T) {
	svg, err := RenderCurveSVG(CurveSpec{
		Title:  `<script>alert("x")</script> & 'y'`,
		XLabel: `t <s&ms>`,
		YLabel: `E "J"`,
		Width:  640,
		Height: 400,
		XS:     []float64{0, 1, 2, 3},
		YS:     []float64{0, 1, 4, 9},
	})
	if err != nil {
		t.Fatalf("RenderCurveSVG error: %v", err)
	}
	assertValidXML(t, svg)
	if strings.Contains(svg, "<script>") {
		t.Fatalf("SVG contains unescaped script tag:\n%s", svg)
	}
	if !strings.Contains(svg, "&lt;script&gt;") {
		t.Fatalf("SVG missing escaped title text:\n%s", svg)
	}
	if !strings.Contains(svg, "<polyline") {
		t.Fatalf("SVG missing polyline:\n%s", svg)
	}
}

func TestRenderMultiCurveSVG(t *testing.T) {
	svg, err := RenderMultiCurveSVG(MultiCurveSpec{
		Title:  "Compare",
		XLabel: "x",
		YLabel: "y",
		Series: []Series{
			{Name: "Euler <bad>", Color: `"><script>evil()</script>`, XS: []float64{0, 1, 2}, YS: []float64{1, 1, 1}},
			{Name: "Verlet", Color: "#00aa55", XS: []float64{0, 1, 2}, YS: []float64{0, 2, 1}},
		},
	})
	if err != nil {
		t.Fatalf("RenderMultiCurveSVG error: %v", err)
	}
	assertValidXML(t, svg)
	if strings.Contains(svg, "<script>") {
		t.Fatalf("XSS leaked into SVG:\n%s", svg)
	}
	if !strings.Contains(svg, "Euler &lt;bad&gt;") || !strings.Contains(svg, "Verlet") {
		t.Fatalf("missing legend entries:\n%s", svg)
	}
}

func TestRenderHeatmapSVGPalettes(t *testing.T) {
	for _, pal := range []string{"", "viridis", "rdbu", "RdBu"} {
		svg, err := RenderHeatmapSVG(HeatmapSpec{
			Title:   "Field <ω> & ψ",
			Rows:    2,
			Cols:    3,
			Data:    []float64{-2, -1, 0, 0.5, 1, 2},
			Palette: pal,
		})
		if err != nil {
			t.Fatalf("palette=%q error: %v", pal, err)
		}
		assertValidXML(t, svg)
		if !strings.Contains(svg, "&lt;ω&gt;") {
			t.Fatalf("palette=%q missing escaped title", pal)
		}
	}

	// Check RdBu maps exact 0 in symmetric [-2, 2] to midpoint white (#f7f7f7).
	svg, err := RenderHeatmapSVG(HeatmapSpec{
		Rows:    1,
		Cols:    3,
		Data:    []float64{-2, 0, 2},
		Palette: "rdbu",
	})
	if err != nil {
		t.Fatalf("rdbu symmetric error: %v", err)
	}
	if !strings.Contains(svg, "#f7f7f7") {
		t.Fatalf("expected RdBu midpoint white #f7f7f7 in:\n%s", svg)
	}
}

func TestPlotRejectsInvalidInputs(t *testing.T) {
	cases := []struct {
		name string
		fn   func() (string, error)
	}{
		{"curve empty", func() (string, error) { return RenderCurveSVG(CurveSpec{}) }},
		{"curve mismatch", func() (string, error) {
			return RenderCurveSVG(CurveSpec{XS: []float64{1, 2}, YS: []float64{1}})
		}},
		{"curve NaN", func() (string, error) {
			return RenderCurveSVG(CurveSpec{XS: []float64{1, math.NaN()}, YS: []float64{1, 2}})
		}},
		{"curve +Inf", func() (string, error) {
			return RenderCurveSVG(CurveSpec{XS: []float64{1, 2}, YS: []float64{1, math.Inf(1)}})
		}},
		{"curve -Inf", func() (string, error) {
			return RenderCurveSVG(CurveSpec{XS: []float64{math.Inf(-1), 2}, YS: []float64{1, 2}})
		}},
		{"curve neg width", func() (string, error) {
			return RenderCurveSVG(CurveSpec{Width: -10, XS: []float64{1}, YS: []float64{2}})
		}},
		{"multi empty", func() (string, error) { return RenderMultiCurveSVG(MultiCurveSpec{}) }},
		{"heatmap zero dims", func() (string, error) {
			return RenderHeatmapSVG(HeatmapSpec{Rows: 0, Cols: 2, Data: []float64{1, 2}})
		}},
		{"heatmap mismatch", func() (string, error) {
			return RenderHeatmapSVG(HeatmapSpec{Rows: 2, Cols: 2, Data: []float64{1, 2, 3}})
		}},
		{"heatmap NaN", func() (string, error) {
			return RenderHeatmapSVG(HeatmapSpec{Rows: 1, Cols: 2, Data: []float64{1, math.NaN()}})
		}},
		{"heatmap Inf", func() (string, error) {
			return RenderHeatmapSVG(HeatmapSpec{Rows: 1, Cols: 2, Data: []float64{1, math.Inf(1)}})
		}},
		{"heatmap bad palette", func() (string, error) {
			return RenderHeatmapSVG(HeatmapSpec{Rows: 1, Cols: 1, Data: []float64{1}, Palette: "rainbow"})
		}},
		{"json NaN", func() (string, error) {
			return RenderJSON(map[string]float64{"bad": math.NaN()})
		}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, err := tc.fn()
			if err == nil || !strings.Contains(err.Error(), "E_RUNTIME_DOMAIN") {
				t.Fatalf("%s: got err=%v, want E_RUNTIME_DOMAIN", tc.name, err)
			}
		})
	}
}

func TestRenderJSONAndWriteFile(t *testing.T) {
	js, err := RenderJSON(map[string]any{"x": []int{1, 2, 3}, "label": "ok"})
	if err != nil {
		t.Fatalf("RenderJSON error: %v", err)
	}
	var parsed map[string]any
	if err := json.Unmarshal([]byte(js), &parsed); err != nil {
		t.Fatalf("invalid JSON output: %v\n%s", err, js)
	}

	outPath := filepath.Join(t.TempDir(), "nested", "dir", "plot.svg")
	if err := WriteFile(outPath, "<svg/>"); err != nil {
		t.Fatalf("WriteFile error: %v", err)
	}
	got, err := os.ReadFile(outPath)
	if err != nil || string(got) != "<svg/>" {
		t.Fatalf("ReadFile = (%q, %v), want \"<svg/>\"", string(got), err)
	}

	if err := WriteFile("   ", "x"); err == nil || !strings.Contains(err.Error(), "E_RUNTIME_DOMAIN") {
		t.Fatalf("WriteFile empty path err = %v, want E_RUNTIME_DOMAIN", err)
	}
}

func TestPlotExtremeFiniteValues(t *testing.T) {
	// sampleLUT must safely clamp NaN, -Inf, and +Inf without panicking.
	if got := sampleLUT(viridisLUT, math.NaN()); got != "#440154" {
		t.Fatalf("sampleLUT(NaN) = %s, want #440154", got)
	}
	if got := sampleLUT(viridisLUT, math.Inf(-1)); got != "#440154" {
		t.Fatalf("sampleLUT(-Inf) = %s, want #440154", got)
	}
	if got := sampleLUT(viridisLUT, math.Inf(1)); got != "#fde725" {
		t.Fatalf("sampleLUT(+Inf) = %s, want #fde725", got)
	}

	// Curve plots with extreme finite values must not emit NaN/Inf.
	curveCases := []struct {
		name string
		spec CurveSpec
	}{
		{"span_1e308", CurveSpec{Title: "ov", XS: []float64{-1e308, 0, 1e308}, YS: []float64{1e308, 1e308, 1e308}}},
		{"span_maxfloat", CurveSpec{Title: "max", XS: []float64{-math.MaxFloat64, math.MaxFloat64}, YS: []float64{math.MaxFloat64, math.MaxFloat64}}},
		{"const_neg_maxfloat", CurveSpec{Title: "nmax", XS: []float64{-math.MaxFloat64}, YS: []float64{-math.MaxFloat64}}},
	}
	for _, tc := range curveCases {
		t.Run("curve_"+tc.name, func(t *testing.T) {
			svg, err := RenderCurveSVG(tc.spec)
			if err != nil {
				t.Fatalf("RenderCurveSVG(%s) error: %v", tc.name, err)
			}
			assertValidXML(t, svg)
			if strings.Contains(svg, "NaN") || strings.Contains(svg, "Inf") {
				t.Fatalf("RenderCurveSVG(%s) emitted NaN/Inf:\n%s", tc.name, svg)
			}
		})
	}

	// Heatmap plots with extreme finite values must not panic or emit NaN/Inf.
	hmCases := []struct {
		name string
		spec HeatmapSpec
		want string
	}{
		{"viridis_1e308", HeatmapSpec{Title: "hm_ov", Rows: 1, Cols: 2, Data: []float64{-1e308, 1e308}}, "#fde725"},
		{"rdbu_1e308_mid", HeatmapSpec{Title: "hm_mid", Rows: 1, Cols: 3, Data: []float64{-1e308, 0, 1e308}, Palette: "rdbu"}, "#f7f7f7"},
		{"viridis_maxfloat_span", HeatmapSpec{Title: "hm_max", Rows: 1, Cols: 2, Data: []float64{-math.MaxFloat64, math.MaxFloat64}}, "#440154"},
		{"viridis_const_maxfloat", HeatmapSpec{Title: "hm_cmax", Rows: 1, Cols: 2, Data: []float64{math.MaxFloat64, math.MaxFloat64}}, "1.80e+308"},
	}
	for _, tc := range hmCases {
		t.Run("heatmap_"+tc.name, func(t *testing.T) {
			svg, err := RenderHeatmapSVG(tc.spec)
			if err != nil {
				t.Fatalf("RenderHeatmapSVG(%s) error: %v", tc.name, err)
			}
			assertValidXML(t, svg)
			if strings.Contains(svg, "NaN") || strings.Contains(svg, "Inf") {
				t.Fatalf("RenderHeatmapSVG(%s) emitted NaN/Inf:\n%s", tc.name, svg)
			}
			if !strings.Contains(svg, tc.want) {
				t.Fatalf("RenderHeatmapSVG(%s) missing expected %q:\n%s", tc.name, tc.want, svg)
			}
		})
	}
}
