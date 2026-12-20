package plot

import (
	"bytes"
	"encoding/json"
	"encoding/xml"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"strings"
)

// ErrCodeRuntimeDomain is the diagnostic code prefix returned for invalid plot inputs.
const ErrCodeRuntimeDomain = "E_RUNTIME_DOMAIN"

const (
	defaultWidth  = 800
	defaultHeight = 500
)

// DomainError reports an invalid plot specification or data domain violation.
type DomainError struct {
	Code    string
	Message string
}

func (e *DomainError) Error() string {
	return e.Code + ": " + e.Message
}

func domainErr(format string, args ...any) error {
	return &DomainError{
		Code:    ErrCodeRuntimeDomain,
		Message: fmt.Sprintf(format, args...),
	}
}

// CurveSpec configures a 2D SVG curve plot.
type CurveSpec struct {
	Title  string
	XLabel string
	YLabel string
	Width  int
	Height int
	XS     []float64
	YS     []float64
}

// Series describes a single named curve within a MultiCurveSpec.
type Series struct {
	Name  string
	Color string
	XS    []float64
	YS    []float64
}

// MultiCurveSpec configures a multi-series 2D SVG curve plot.
type MultiCurveSpec struct {
	Title  string
	XLabel string
	YLabel string
	Width  int
	Height int
	Series []Series
}

// HeatmapSpec configures a 2D SVG heatmap plot.
type HeatmapSpec struct {
	Title   string
	Width   int
	Height  int
	Rows    int
	Cols    int
	Data    []float64
	Palette string // "viridis" (default) | "rdbu"
}

var defaultSeriesColors = []string{
	"#1f77b4",
	"#d62728",
	"#2ca02c",
	"#ff7f0e",
	"#9467bd",
	"#17becf",
	"#8c564b",
	"#e377c2",
}

type rgb struct {
	r, g, b uint8
}

// Viridis 9-stop perceptually uniform LUT.
var viridisLUT = []rgb{
	{68, 1, 84},
	{72, 40, 120},
	{62, 74, 137},
	{49, 104, 142},
	{38, 130, 142},
	{31, 158, 137},
	{53, 183, 121},
	{109, 205, 89},
	{180, 222, 44},
	{253, 231, 37},
}

// RdBu 11-stop ColorBrewer diverging LUT (blue -> white -> red for negative -> zero -> positive).
var rdbuLUT = []rgb{
	{5, 48, 97},
	{33, 102, 172},
	{67, 147, 195},
	{146, 197, 222},
	{209, 229, 240},
	{247, 247, 247},
	{253, 219, 199},
	{244, 165, 130},
	{214, 96, 77},
	{178, 24, 43},
	{103, 0, 31},
}

func sampleLUT(lut []rgb, t float64) string {
	if math.IsNaN(t) || t <= 0 {
		c := lut[0]
		return fmt.Sprintf("#%02x%02x%02x", c.r, c.g, c.b)
	}
	if t >= 1 {
		c := lut[len(lut)-1]
		return fmt.Sprintf("#%02x%02x%02x", c.r, c.g, c.b)
	}
	pos := t * float64(len(lut)-1)
	idx := int(math.Floor(pos))
	if idx < 0 {
		idx = 0
	}
	if idx >= len(lut)-1 {
		idx = len(lut) - 2
	}
	frac := pos - float64(idx)
	c0, c1 := lut[idx], lut[idx+1]
	r := uint8(math.Round(float64(c0.r) + frac*float64(int(c1.r)-int(c0.r))))
	g := uint8(math.Round(float64(c0.g) + frac*float64(int(c1.g)-int(c0.g))))
	b := uint8(math.Round(float64(c0.b) + frac*float64(int(c1.b)-int(c0.b))))
	return fmt.Sprintf("#%02x%02x%02x", r, g, b)
}

func xmlEscape(s string) string {
	var buf bytes.Buffer
	_ = xml.EscapeText(&buf, []byte(s))
	return buf.String()
}

func sanitizeColor(c, fallback string) string {
	c = strings.TrimSpace(c)
	if len(c) == 4 || len(c) == 7 {
		if c[0] == '#' {
			valid := true
			for i := 1; i < len(c); i++ {
				ch := c[i]
				if !((ch >= '0' && ch <= '9') || (ch >= 'a' && ch <= 'f') || (ch >= 'A' && ch <= 'F')) {
					valid = false
					break
				}
			}
			if valid {
				return c
			}
		}
	}
	if len(c) > 0 && len(c) <= 24 {
		valid := true
		for i := 0; i < len(c); i++ {
			ch := c[i]
			if !((ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z')) {
				valid = false
				break
			}
		}
		if valid {
			return c
		}
	}
	return fallback
}

func resolveDimensions(w, h int) (int, int, error) {
	if w < 0 {
		return 0, 0, domainErr("plot width must be non-negative, got %d", w)
	}
	if h < 0 {
		return 0, 0, domainErr("plot height must be non-negative, got %d", h)
	}
	if w == 0 {
		w = defaultWidth
	}
	if h == 0 {
		h = defaultHeight
	}
	return w, h, nil
}

func validateSeries(name string, xs, ys []float64) error {
	prefix := ""
	if name != "" {
		prefix = fmt.Sprintf("series %q: ", name)
	}
	if len(xs) == 0 || len(ys) == 0 {
		return domainErr("%sempty plot data", prefix)
	}
	if len(xs) != len(ys) {
		return domainErr("%smismatched data lengths: xs=%d, ys=%d", prefix, len(xs), len(ys))
	}
	for i := range xs {
		if math.IsNaN(xs[i]) || math.IsInf(xs[i], 0) {
			return domainErr("%sinvalid x value %v at index %d", prefix, xs[i], i)
		}
		if math.IsNaN(ys[i]) || math.IsInf(ys[i], 0) {
			return domainErr("%sinvalid y value %v at index %d", prefix, ys[i], i)
		}
	}
	return nil
}

func norm01(v, minV, maxV float64) float64 {
	if !(maxV > minV) {
		return 0.5
	}
	var t float64
	span := maxV - minV
	if !math.IsInf(span, 0) && !math.IsNaN(span) && span > 0 {
		num := v - minV
		if !math.IsInf(num, 0) && !math.IsNaN(num) {
			t = num / span
		} else {
			halfMin := minV * 0.5
			halfMax := maxV * 0.5
			halfSpan := halfMax - halfMin
			if halfSpan == 0 || math.IsNaN(halfSpan) {
				return 0.5
			}
			t = (v*0.5 - halfMin) / halfSpan
		}
	} else {
		halfMin := minV * 0.5
		halfMax := maxV * 0.5
		halfSpan := halfMax - halfMin
		if halfSpan == 0 || math.IsNaN(halfSpan) {
			return 0.5
		}
		t = (v*0.5 - halfMin) / halfSpan
	}
	if math.IsNaN(t) {
		return 0.5
	}
	if t < 0 {
		return 0
	}
	if t > 1 {
		return 1
	}
	return t
}

func lerpTick(minV, maxV, frac float64) float64 {
	if frac <= 0 {
		return minV
	}
	if frac >= 1 {
		return maxV
	}
	if minV == maxV {
		return minV
	}
	span := maxV - minV
	if !math.IsInf(span, 0) && !math.IsNaN(span) {
		v := minV + frac*span
		if !math.IsInf(v, 0) && !math.IsNaN(v) {
			return v
		}
	}
	v := (1.0-frac)*minV + frac*maxV
	if math.IsNaN(v) {
		return minV
	}
	if math.IsInf(v, 1) {
		return maxV
	}
	if math.IsInf(v, -1) {
		return minV
	}
	return v
}

func expandConstantBounds(minV, maxV float64) (float64, float64) {
	if maxV > minV {
		return minV, maxV
	}
	pad := math.Abs(minV) * 0.1
	if pad == 0 {
		pad = 1.0
	}
	lo := minV - pad
	hi := maxV + pad
	if math.IsInf(lo, 0) || math.IsInf(hi, 0) {
		if math.IsInf(lo, 0) {
			lo = minV
		}
		if math.IsInf(hi, 0) {
			hi = maxV
		}
		if hi <= lo {
			if minV >= 0 {
				lo = minV * 0.9
				hi = maxV
			} else {
				lo = minV
				hi = maxV * 0.9
			}
		}
	}
	return lo, hi
}

func formatTick(v float64) string {
	if math.Abs(v) < 1e-12 {
		return "0"
	}
	if math.Abs(v) >= 1e4 || math.Abs(v) < 1e-3 {
		return fmt.Sprintf("%.2e", v)
	}
	return fmt.Sprintf("%.4g", v)
}

func writeSVGHeader(sb *strings.Builder, w, h int, title string) {
	fmt.Fprintf(sb, `<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" viewBox="0 0 %d %d" font-family="sans-serif">`, w, h, w, h)
	sb.WriteByte('\n')
	if title != "" {
		fmt.Fprintf(sb, `  <title>%s</title>`+"\n", xmlEscape(title))
	}
	fmt.Fprintf(sb, `  <rect x="0" y="0" width="%d" height="%d" fill="#ffffff"/>`+"\n", w, h)
}

// RenderCurveSVG renders a single curve plot as standalone XML-escaped SVG.
func RenderCurveSVG(spec CurveSpec) (string, error) {
	return RenderMultiCurveSVG(MultiCurveSpec{
		Title:  spec.Title,
		XLabel: spec.XLabel,
		YLabel: spec.YLabel,
		Width:  spec.Width,
		Height: spec.Height,
		Series: []Series{
			{
				Color: defaultSeriesColors[0],
				XS:    spec.XS,
				YS:    spec.YS,
			},
		},
	})
}

// RenderMultiCurveSVG renders one or more named curves as standalone XML-escaped SVG.
func RenderMultiCurveSVG(spec MultiCurveSpec) (string, error) {
	w, h, err := resolveDimensions(spec.Width, spec.Height)
	if err != nil {
		return "", err
	}
	if len(spec.Series) == 0 {
		return "", domainErr("empty series list")
	}

	minX, maxX := math.Inf(1), math.Inf(-1)
	minY, maxY := math.Inf(1), math.Inf(-1)
	hasLegend := false
	for _, s := range spec.Series {
		if err := validateSeries(s.Name, s.XS, s.YS); err != nil {
			return "", err
		}
		if s.Name != "" {
			hasLegend = true
		}
		for i := range s.XS {
			if s.XS[i] < minX {
				minX = s.XS[i]
			}
			if s.XS[i] > maxX {
				maxX = s.XS[i]
			}
			if s.YS[i] < minY {
				minY = s.YS[i]
			}
			if s.YS[i] > maxY {
				maxY = s.YS[i]
			}
		}
	}
	minX, maxX = expandConstantBounds(minX, maxX)
	minY, maxY = expandConstantBounds(minY, maxY)

	marginLeft := 72.0
	marginRight := 28.0
	if hasLegend {
		marginRight = 150.0
	}
	marginTop := 48.0
	marginBottom := 56.0
	if w < 220 {
		marginLeft = float64(w) * 0.15
		marginRight = float64(w) * 0.08
	}
	if h < 160 {
		marginTop = float64(h) * 0.15
		marginBottom = float64(h) * 0.18
	}
	plotW := float64(w) - marginLeft - marginRight
	plotH := float64(h) - marginTop - marginBottom
	if plotW < 1 {
		plotW = 1
	}
	if plotH < 1 {
		plotH = 1
	}

	mapX := func(x float64) float64 {
		return marginLeft + norm01(x, minX, maxX)*plotW
	}
	mapY := func(y float64) float64 {
		return marginTop + plotH - norm01(y, minY, maxY)*plotH
	}

	var sb strings.Builder
	writeSVGHeader(&sb, w, h, spec.Title)

	if spec.Title != "" {
		fmt.Fprintf(&sb, `  <text x="%.2f" y="%.2f" text-anchor="middle" font-size="16" font-weight="bold" fill="#222222">%s</text>`+"\n",
			marginLeft+plotW/2, math.Max(18, marginTop*0.55), xmlEscape(spec.Title))
	}

	// Plot frame and grid lines
	fmt.Fprintf(&sb, `  <rect x="%.2f" y="%.2f" width="%.2f" height="%.2f" fill="#fafafa" stroke="#333333" stroke-width="1"/>`+"\n",
		marginLeft, marginTop, plotW, plotH)

	const ticks = 4
	for i := 0; i <= ticks; i++ {
		frac := float64(i) / float64(ticks)
		xv := lerpTick(minX, maxX, frac)
		px := marginLeft + frac*plotW
		if i > 0 && i < ticks {
			fmt.Fprintf(&sb, `  <line x1="%.2f" y1="%.2f" x2="%.2f" y2="%.2f" stroke="#e0e0e0" stroke-width="1"/>`+"\n",
				px, marginTop, px, marginTop+plotH)
		}
		fmt.Fprintf(&sb, `  <line x1="%.2f" y1="%.2f" x2="%.2f" y2="%.2f" stroke="#333333" stroke-width="1"/>`+"\n",
			px, marginTop+plotH, px, marginTop+plotH+5)
		fmt.Fprintf(&sb, `  <text x="%.2f" y="%.2f" text-anchor="middle" font-size="11" fill="#444444">%s</text>`+"\n",
			px, marginTop+plotH+19, xmlEscape(formatTick(xv)))

		yv := lerpTick(minY, maxY, frac)
		py := marginTop + plotH - frac*plotH
		if i > 0 && i < ticks {
			fmt.Fprintf(&sb, `  <line x1="%.2f" y1="%.2f" x2="%.2f" y2="%.2f" stroke="#e0e0e0" stroke-width="1"/>`+"\n",
				marginLeft, py, marginLeft+plotW, py)
		}
		fmt.Fprintf(&sb, `  <line x1="%.2f" y1="%.2f" x2="%.2f" y2="%.2f" stroke="#333333" stroke-width="1"/>`+"\n",
			marginLeft-5, py, marginLeft, py)
		fmt.Fprintf(&sb, `  <text x="%.2f" y="%.2f" text-anchor="end" font-size="11" fill="#444444">%s</text>`+"\n",
			marginLeft-9, py+4, xmlEscape(formatTick(yv)))
	}

	if spec.XLabel != "" {
		fmt.Fprintf(&sb, `  <text x="%.2f" y="%.2f" text-anchor="middle" font-size="12" fill="#222222">%s</text>`+"\n",
			marginLeft+plotW/2, float64(h)-14, xmlEscape(spec.XLabel))
	}
	if spec.YLabel != "" {
		cy := marginTop + plotH/2
		fmt.Fprintf(&sb, `  <text x="18" y="%.2f" text-anchor="middle" font-size="12" fill="#222222" transform="rotate(-90 18 %.2f)">%s</text>`+"\n",
			cy, cy, xmlEscape(spec.YLabel))
	}

	// Series polylines
	for si, s := range spec.Series {
		color := sanitizeColor(s.Color, defaultSeriesColors[si%len(defaultSeriesColors)])
		var pts strings.Builder
		for i := range s.XS {
			if i > 0 {
				pts.WriteByte(' ')
			}
			fmt.Fprintf(&pts, "%.2f,%.2f", mapX(s.XS[i]), mapY(s.YS[i]))
		}
		fmt.Fprintf(&sb, `  <polyline fill="none" stroke="%s" stroke-width="2" stroke-linejoin="round" stroke-linecap="round" points="%s"/>`+"\n",
			xmlEscape(color), pts.String())
	}

	// Legend for named multi-series plots
	if hasLegend {
		lx := marginLeft + plotW + 14
		ly := marginTop + 8
		for si, s := range spec.Series {
			if s.Name == "" {
				continue
			}
			color := sanitizeColor(s.Color, defaultSeriesColors[si%len(defaultSeriesColors)])
			fmt.Fprintf(&sb, `  <line x1="%.2f" y1="%.2f" x2="%.2f" y2="%.2f" stroke="%s" stroke-width="2.5"/>`+"\n",
				lx, ly, lx+18, ly, xmlEscape(color))
			fmt.Fprintf(&sb, `  <text x="%.2f" y="%.2f" font-size="11" fill="#222222">%s</text>`+"\n",
				lx+24, ly+4, xmlEscape(s.Name))
			ly += 18
		}
	}

	sb.WriteString("</svg>\n")
	return sb.String(), nil
}

// RenderHeatmapSVG renders a 2D heatmap as standalone XML-escaped SVG using the
// "viridis" (default) or "rdbu" palette.
func RenderHeatmapSVG(spec HeatmapSpec) (string, error) {
	w, h, err := resolveDimensions(spec.Width, spec.Height)
	if err != nil {
		return "", err
	}
	if spec.Rows <= 0 || spec.Cols <= 0 {
		return "", domainErr("heatmap rows and cols must be positive, got rows=%d cols=%d", spec.Rows, spec.Cols)
	}
	if spec.Rows > math.MaxInt/spec.Cols {
		return "", domainErr("heatmap dimensions overflow: rows=%d cols=%d", spec.Rows, spec.Cols)
	}
	expected := spec.Rows * spec.Cols
	if len(spec.Data) == 0 {
		return "", domainErr("empty heatmap data")
	}
	if len(spec.Data) != expected {
		return "", domainErr("heatmap data length mismatch: got %d, want %d (%dx%d)", len(spec.Data), expected, spec.Rows, spec.Cols)
	}

	palette := strings.ToLower(strings.TrimSpace(spec.Palette))
	var lut []rgb
	isDiverging := false
	switch palette {
	case "", "viridis":
		lut = viridisLUT
	case "rdbu":
		lut = rdbuLUT
		isDiverging = true
	default:
		return "", domainErr("unknown heatmap palette %q (want \"viridis\" or \"rdbu\")", spec.Palette)
	}

	minV, maxV := math.Inf(1), math.Inf(-1)
	for i, v := range spec.Data {
		if math.IsNaN(v) || math.IsInf(v, 0) {
			return "", domainErr("invalid heatmap value %v at index %d", v, i)
		}
		if v < minV {
			minV = v
		}
		if v > maxV {
			maxV = v
		}
	}
	if isDiverging && minV < 0 && maxV > 0 {
		absMax := math.Max(math.Abs(minV), math.Abs(maxV))
		minV, maxV = -absMax, absMax
	}

	marginLeft := 36.0
	marginRight := 88.0
	marginTop := 48.0
	marginBottom := 28.0
	if w < 180 {
		marginLeft = float64(w) * 0.08
		marginRight = float64(w) * 0.25
	}
	if h < 120 {
		marginTop = float64(h) * 0.18
		marginBottom = float64(h) * 0.12
	}
	plotW := float64(w) - marginLeft - marginRight
	plotH := float64(h) - marginTop - marginBottom
	if plotW < 1 {
		plotW = 1
	}
	if plotH < 1 {
		plotH = 1
	}
	cellW := plotW / float64(spec.Cols)
	cellH := plotH / float64(spec.Rows)

	var sb strings.Builder
	writeSVGHeader(&sb, w, h, spec.Title)

	if spec.Title != "" {
		fmt.Fprintf(&sb, `  <text x="%.2f" y="%.2f" text-anchor="middle" font-size="16" font-weight="bold" fill="#222222">%s</text>`+"\n",
			marginLeft+plotW/2, math.Max(18, marginTop*0.55), xmlEscape(spec.Title))
	}

	// Heatmap cells
	for r := 0; r < spec.Rows; r++ {
		for c := 0; c < spec.Cols; c++ {
			v := spec.Data[r*spec.Cols+c]
			t := norm01(v, minV, maxV)
			color := sampleLUT(lut, t)
			x := marginLeft + float64(c)*cellW
			y := marginTop + float64(r)*cellH
			fmt.Fprintf(&sb, `  <rect x="%.2f" y="%.2f" width="%.2f" height="%.2f" fill="%s"/>`+"\n",
				x, y, cellW+0.25, cellH+0.25, color)
		}
	}
	fmt.Fprintf(&sb, `  <rect x="%.2f" y="%.2f" width="%.2f" height="%.2f" fill="none" stroke="#333333" stroke-width="1"/>`+"\n",
		marginLeft, marginTop, plotW, plotH)

	// Colorbar
	cbX := marginLeft + plotW + 16
	cbW := 16.0
	const cbSteps = 64
	stepH := plotH / float64(cbSteps)
	for i := 0; i < cbSteps; i++ {
		t := 1.0 - float64(i)/float64(cbSteps-1)
		y := marginTop + float64(i)*stepH
		fmt.Fprintf(&sb, `  <rect x="%.2f" y="%.2f" width="%.2f" height="%.2f" fill="%s"/>`+"\n",
			cbX, y, cbW, stepH+0.5, sampleLUT(lut, t))
	}
	fmt.Fprintf(&sb, `  <rect x="%.2f" y="%.2f" width="%.2f" height="%.2f" fill="none" stroke="#333333" stroke-width="1"/>`+"\n",
		cbX, marginTop, cbW, plotH)
	fmt.Fprintf(&sb, `  <text x="%.2f" y="%.2f" font-size="11" fill="#444444">%s</text>`+"\n",
		cbX+cbW+6, marginTop+8, xmlEscape(formatTick(maxV)))
	fmt.Fprintf(&sb, `  <text x="%.2f" y="%.2f" font-size="11" fill="#444444">%s</text>`+"\n",
		cbX+cbW+6, marginTop+plotH/2+4, xmlEscape(formatTick(lerpTick(minV, maxV, 0.5))))
	fmt.Fprintf(&sb, `  <text x="%.2f" y="%.2f" font-size="11" fill="#444444">%s</text>`+"\n",
		cbX+cbW+6, marginTop+plotH, xmlEscape(formatTick(minV)))

	sb.WriteString("</svg>\n")
	return sb.String(), nil
}

// RenderJSON encodes data as indented JSON, returning E_RUNTIME_DOMAIN on invalid values (e.g. NaN/Inf).
func RenderJSON(data any) (string, error) {
	b, err := json.MarshalIndent(data, "", "  ")
	if err != nil {
		return "", domainErr("JSON encoding failed: %v", err)
	}
	return string(b) + "\n", nil
}

// WriteFile creates parent directories as needed and writes content to path.
func WriteFile(path, content string) error {
	if strings.TrimSpace(path) == "" {
		return domainErr("output file path must not be empty")
	}
	dir := filepath.Dir(path)
	if dir != "" && dir != "." {
		if err := os.MkdirAll(dir, 0o755); err != nil {
			return fmt.Errorf("plot: mkdir %q: %w", dir, err)
		}
	}
	if err := os.WriteFile(path, []byte(content), 0o644); err != nil {
		return fmt.Errorf("plot: write %q: %w", path, err)
	}
	return nil
}
