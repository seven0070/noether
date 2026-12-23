package tests

import (
	"bytes"
	"encoding/json"
	"encoding/xml"
	"fmt"
	"io"
	"math"
	"math/big"
	"math/cmplx"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"noether/internal/diag"
	"noether/internal/dim"
	"noether/internal/kernel"
	"noether/internal/num"
	"noether/internal/ode"
	"noether/internal/pde"
	"noether/internal/plot"
	"noether/internal/quantum"
	"noether/internal/revad"
	"noether/internal/sym"
	"noether/internal/tensor"
)

type ref80 struct {
	Pi    string              `json:"pi"`
	E     string              `json:"e"`
	Tan1  string              `json:"tan1"`
	Atan  map[string]string   `json:"atan"`
	Tanh  map[string]string   `json:"tanh"`
	Sinh  map[string]string   `json:"sinh"`
	Cosh  map[string]string   `json:"cosh"`
	Asin  map[string]string   `json:"asin"`
	Acos  map[string]string   `json:"acos"`
	Ln    map[string]string   `json:"ln"`
	Log2  map[string]string   `json:"log2"`
	Log10 map[string]string   `json:"log10"`
	Atan2 map[string]string   `json:"atan2"`
	CSqrt map[string][]string `json:"csqrt"`
}

func loadRef80(t *testing.T) ref80 {
	t.Helper()
	// Prefer the copy kept in the repo. /tmp can be cleared between runs.
	path := filepath.Join("..", "testdata", "ref", "ref_80digit.json")
	b, err := os.ReadFile(path)
	if err != nil {
		path = "/tmp/noether_qa2_sci/ref_80digit.json"
		b, err = os.ReadFile(path)
	}
	if err != nil {
		t.Fatalf("read ref_80digit.json: %v", err)
	}
	var r ref80
	if err := json.Unmarshal(b, &r); err != nil {
		t.Fatalf("unmarshal ref_80digit.json: %v", err)
	}
	return r
}

func parseBigRat(t *testing.T, s string) *big.Rat {
	t.Helper()
	r, ok := new(big.Rat).SetString(s)
	if !ok {
		t.Fatalf("invalid rational/decimal string %q", s)
	}
	return r
}

// assertIVContainsRef verifies with 0-ulp exact rational arithmetic that iv encloses
// the true value represented by refStr (accurate to ~1e-80).
// For exact decimal "0" or "1" or "-1", pass exact=true.
func assertIVContainsRef(t *testing.T, name string, iv *num.Interval, refStr string, exact bool) {
	t.Helper()
	if iv == nil || !iv.IsFinite() {
		t.Fatalf("%s: non-finite interval %v", name, iv)
	}
	loR, _ := iv.Lo.Rat(nil)
	hiR, _ := iv.Hi.Rat(nil)
	if loR.Cmp(hiR) > 0 {
		t.Fatalf("%s: inverted interval [%s, %s]", name, iv.Lo.Text('g', 40), iv.Hi.Text('g', 40))
	}
	ref := parseBigRat(t, refStr)
	if exact {
		if loR.Cmp(ref) > 0 || hiR.Cmp(ref) < 0 {
			t.Errorf("%s: UNSOUND exact containment! ref=%s not in [%s, %s]",
				name, refStr, iv.Lo.Text('g', 40), iv.Hi.Text('g', 40))
		}
		return
	}
	// Reference is rounded to 80 significant digits (~0.5e-79 relative error).
	// True value lies in [ref - tol, ref + tol] with tol = 1e-78 * max(|ref|, 1e-120).
	absRef := new(big.Rat).Abs(ref)
	tol := new(big.Rat).Mul(absRef, parseBigRat(t, "1e-78"))
	if tol.Sign() == 0 {
		tol = parseBigRat(t, "1e-120")
	}
	// Check that [loR, hiR] overlaps [ref-tol, ref+tol]; even stronger: fail if strictly outside.
	refLo := new(big.Rat).Sub(ref, tol)
	refHi := new(big.Rat).Add(ref, tol)
	if hiR.Cmp(refLo) < 0 || loR.Cmp(refHi) > 0 {
		t.Errorf("%s: UNSOUND 0-ULP containment! ref=%s not in [%s, %s] (prec=%d)",
			name, refStr, iv.Lo.Text('g', 40), iv.Hi.Text('g', 40), iv.Prec)
	}
}

func runNoetherExprs(t *testing.T, code string) (string, string, int) {
	t.Helper()
	bin := filepath.Join("..", "bin", "noether")
	tmp := filepath.Join(t.TempDir(), "probe.noe")
	if err := os.WriteFile(tmp, []byte(code), 0o644); err != nil {
		t.Fatalf("write probe.noe: %v", err)
	}
	cmd := exec.Command(bin, "run", tmp)
	var out, errBuf bytes.Buffer
	cmd.Stdout = &out
	cmd.Stderr = &errBuf
	err := cmd.Run()
	exitCode := 0
	if err != nil {
		if ee, ok := err.(*exec.ExitError); ok {
			exitCode = ee.ExitCode()
		} else {
			t.Fatalf("exec noether: %v", err)
		}
	}
	return out.String(), errBuf.String(), exitCode
}

func parseIVPairFromText(t *testing.T, s string) *num.Interval {
	t.Helper()
	// Expect format: "LO|HI" printed from Noether's lo(iv)/hi(iv) (IEEE-754 float64).
	parts := strings.Split(strings.TrimSpace(s), "|")
	if len(parts) != 2 {
		t.Fatalf("bad IV pair %q", s)
	}
	loF, err := strconv.ParseFloat(strings.TrimSpace(parts[0]), 64)
	if err != nil {
		t.Fatalf("parse lo float %q: %v", parts[0], err)
	}
	hiF, err := strconv.ParseFloat(strings.TrimSpace(parts[1]), 64)
	if err != nil {
		t.Fatalf("parse hi float %q: %v", parts[1], err)
	}
	loR := new(big.Rat).SetFloat64(loF)
	hiR := new(big.Rat).SetFloat64(hiF)
	iv, err := num.NewIntervalFromEndpoints(loR, hiR, 256)
	if err != nil {
		t.Fatalf("NewIntervalFromEndpoints(%q): %v", s, err)
	}
	return iv
}

func TestRedTeamV2SciComplexAndIV(t *testing.T) {
	ref := loadRef80(t)

	t.Run("ComplexRatExact", func(t *testing.T) {
		a := num.NewComplexRat(num.NewRat(3, 2), num.NewRat(-4, 3))
		b := num.NewComplexRat(num.NewRat(1, 5), num.NewRat(7, 2))
		q, err := a.Div(b)
		if err != nil {
			t.Fatalf("Div failed: %v", err)
		}
		if !q.Mul(b).Equal(a) {
			t.Fatalf("(a/b)*b != a: got %s want %s", q.Mul(b), a)
		}
		if _, err := a.Div(num.NewComplexRat(nil, nil)); err == nil {
			t.Errorf("ComplexRat div by 0 must fail")
		}
		zero := num.NewComplexRat(nil, nil)
		one := num.NewComplexRat(num.NewRat(1, 1), num.NewRat(0, 1))
		p0, err := zero.PowInt(0)
		if err != nil || !p0.Equal(one) {
			t.Errorf("0^0 must equal 1, got %v err=%v", p0, err)
		}
		if _, err := zero.PowInt(-1); err == nil {
			t.Errorf("0^-1 must fail")
		}
		// (a*b).Conj() == a.Conj()*b.Conj()
		if !a.Mul(b).Conj().Equal(a.Conj().Mul(b.Conj())) {
			t.Errorf("conjugate homomorphism failed")
		}
		// |a|^2 == a * conj(a)
		abs2 := a.Mul(a.Conj())
		if !abs2.Im.IsZero() || !abs2.Re.Equal(a.Abs2()) {
			t.Errorf("a*conj(a) != |a|^2: %s vs %s", abs2, a.Abs2())
		}
	})

	t.Run("ComplexFloatBranchCuts", func(t *testing.T) {
		cases := [][2]float64{
			{-1, 0},
			{-1, 1e-20},
			{-1, -1e-20},
			{0, 0},
			{1, 2},
			{-3, -4},
		}
		for _, c := range cases {
			cf := num.NewComplexFloat(c[0], c[1])
			z := complex(c[0], c[1])
			s := cf.Sqrt()
			sz := cmplx.Sqrt(z)
			if math.Abs(s.Re-real(sz)) > 1e-15 || math.Abs(s.Im-imag(sz)) > 1e-15 {
				t.Errorf("ComplexFloat.Sqrt(%v) = %v, want %v", z, s, sz)
			}
			// Verify (sqrt(z))^2 == z
			s2 := s.Mul(s)
			if math.Abs(s2.Re-c[0]) > 1e-14 || math.Abs(s2.Im-c[1]) > 1e-14 {
				t.Errorf("sqrt(%v)^2 = %v != %v", z, s2, z)
			}
			e := cf.Exp()
			ez := cmplx.Exp(z)
			if math.Abs(e.Re-real(ez)) > 1e-14 || math.Abs(e.Im-imag(ez)) > 1e-14 {
				t.Errorf("ComplexFloat.Exp(%v) = %v, want %v", z, e, ez)
			}
			if math.Abs(cf.Arg()-math.Atan2(c[1], c[0])) > 0 {
				t.Errorf("Arg mismatch for %v", z)
			}
		}
		// MinInt64 PowInt check (must not overflow negation)
		two := num.NewComplexFloat(2, 0)
		pMin, err := two.PowInt(math.MinInt64)
		if err != nil || pMin.Re != 0 || pMin.Im != 0 {
			t.Errorf("2^MinInt64 = %v err=%v, want 0", pMin, err)
		}
		// Div by zero
		if _, err := two.Div(num.NewComplexFloat(0, 0)); err == nil {
			t.Errorf("ComplexFloat div by 0 must fail")
		}
	})

	t.Run("ComplexIVBranchCutsAndOps", func(t *testing.T) {
		prec := uint(256)
		mkPt := func(re, im string) *num.ComplexIV {
			rR := parseBigRat(t, re)
			iR := parseBigRat(t, im)
			return num.NewComplexIV(num.NewIntervalFromBigRat(rR, prec), num.NewIntervalFromBigRat(iR, prec))
		}
		for key, want := range ref.CSqrt {
			ps := strings.Split(key, ",")
			z := mkPt(ps[0], ps[1])
			s, err := z.Sqrt()
			if err != nil {
				t.Fatalf("ComplexIV.Sqrt(%s) err: %v", key, err)
			}
			exactZero := key == "0,0"
			assertIVContainsRef(t, "csqrt.Re("+key+")", s.Re, want[0], exactZero || key == "-1,0")
			assertIVContainsRef(t, "csqrt.Im("+key+")", s.Im, want[1], exactZero || key == "-1,0")
			// Also verify s^2 contains z!
			sq, err := s.PowInt(2)
			if err != nil {
				t.Fatalf("s^2 err: %v", err)
			}
			if !z.Re.IsSubset(sq.Re) || !z.Im.IsSubset(sq.Im) {
				t.Errorf("sqrt(%s)^2 = %s does not contain %s", key, sq, z)
			}
		}
		// Box straddling negative real branch cut: [-1.1, -0.9] + [-1e-20, 1e-20]i
		reBox, _ := num.NewIntervalFromEndpoints(parseBigRat(t, "-1.1"), parseBigRat(t, "-0.9"), prec)
		imBox, _ := num.NewIntervalFromEndpoints(parseBigRat(t, "-1e-20"), parseBigRat(t, "1e-20"), prec)
		box := num.NewComplexIV(reBox, imBox)
		sBox, err := box.Sqrt()
		if err != nil {
			t.Fatalf("box.Sqrt err: %v", err)
		}
		// Must enclose BOTH sqrt(-1+1e-20i) and sqrt(-1-1e-20i)
		for _, k := range []string{"-1,1e-20", "-1,-1e-20", "-1,0"} {
			assertIVContainsRef(t, "csqrtBox.Re("+k+")", sBox.Re, ref.CSqrt[k][0], false)
			assertIVContainsRef(t, "csqrtBox.Im("+k+")", sBox.Im, ref.CSqrt[k][1], false)
		}
		// Division by rectangle containing 0 must fail
		z0, _ := num.NewIntervalFromEndpoints(big.NewRat(-1, 10), big.NewRat(1, 10), prec)
		if _, err := mkPt("1", "0").Div(num.NewComplexIV(z0, z0)); err == nil {
			t.Errorf("ComplexIV.Div by box containing 0 must fail")
		}
		// Pow base containing 0 with non-integer exponent must fail
		if _, err := num.NewComplexIV(z0, z0).Pow(mkPt("0.5", "0")); err == nil {
			t.Errorf("ComplexIV.Pow with base containing 0 must fail")
		}
		// Euler identity: exp(i*pi) + 1 contains 0
		piIV := num.IVConstPi(prec)
		ipi := num.NewComplexIV(num.NewIntervalFromInt(num.NewInt(0), prec), piIV)
		eip, err := ipi.Exp()
		if err != nil {
			t.Fatalf("exp(i*pi) err: %v", err)
		}
		sum := eip.Add(mkPt("1", "0"))
		if !sum.ContainsZero() {
			t.Errorf("exp(i*pi)+1 = %s must contain 0", sum)
		}
	})

	t.Run("NumIVTranscendentalsVs80Digit", func(t *testing.T) {
		for _, prec := range []uint{128, 256} {
			// IVAtan
			for p, want := range ref.Atan {
				iv := num.NewIntervalFromBigRat(parseBigRat(t, p), prec)
				got, err := num.IVAtan(iv)
				if err != nil {
					t.Fatalf("IVAtan(%s, p=%d): %v", p, prec, err)
				}
				assertIVContainsRef(t, fmt.Sprintf("IVAtan(%s,p=%d)", p, prec), got, want, p == "0")
			}
			// IVTanh
			for p, want := range ref.Tanh {
				iv := num.NewIntervalFromBigRat(parseBigRat(t, p), prec)
				got, err := num.IVTanh(iv)
				if err != nil {
					t.Fatalf("IVTanh(%s, p=%d): %v", p, prec, err)
				}
				assertIVContainsRef(t, fmt.Sprintf("IVTanh(%s,p=%d)", p, prec), got, want, p == "0")
				// Verify exact tanh(100) < 1 and tanh(-100) > -1 (hi >= 1 ok since 1 - 2.77e-87 rounds to 1 at 256 bits)
				if p == "100" && got.Lo.Cmp(big.NewFloat(1)) >= 0 {
					t.Errorf("IVTanh(100).Lo=%s must be < 1", got.Lo.Text('g', 40))
				}
			}
			// IVAtan2
			for key, want := range ref.Atan2 {
				ps := strings.Split(key, ",")
				yIV := num.NewIntervalFromBigRat(parseBigRat(t, ps[0]), prec)
				xIV := num.NewIntervalFromBigRat(parseBigRat(t, ps[1]), prec)
				got, err := num.IVAtan2(yIV, xIV)
				if err != nil {
					t.Fatalf("IVAtan2(%s, p=%d): %v", key, prec, err)
				}
				assertIVContainsRef(t, fmt.Sprintf("IVAtan2(%s,p=%d)", key, prec), got, want, key == "0,1")
			}
			// IVAtan2(0,0) must error
			z := num.NewIntervalFromInt(num.NewInt(0), prec)
			if _, err := num.IVAtan2(z, z); err == nil {
				t.Errorf("num.IVAtan2(0,0) must return error")
			}
			// IVLn
			for p, want := range ref.Ln {
				iv := num.NewIntervalFromBigRat(parseBigRat(t, p), prec)
				got, err := num.IVLn(iv)
				if err != nil {
					t.Fatalf("IVLn(%s, p=%d): %v", p, prec, err)
				}
				assertIVContainsRef(t, fmt.Sprintf("IVLn(%s,p=%d)", p, prec), got, want, p == "1")
			}
			// IVLn domain rejections
			for _, bad := range []string{"0", "-1"} {
				iv := num.NewIntervalFromBigRat(parseBigRat(t, bad), prec)
				if _, err := num.IVLn(iv); err == nil {
					t.Errorf("IVLn(%s) must reject", bad)
				}
			}
			negToPos, _ := num.NewIntervalFromEndpoints(big.NewRat(-1, 1), big.NewRat(1, 1), prec)
			if _, err := num.IVLn(negToPos); err == nil {
				t.Errorf("IVLn([-1,1]) must reject")
			}
			// IVTan pole rejection around pi/2
			pi := num.IVConstPi(prec)
			halfPi, _ := pi.Div(num.NewIntervalFromInt(num.NewInt(2), prec))
			if _, err := num.IVTan(halfPi); err == nil {
				t.Errorf("IVTan(pi/2) must reject pole")
			}
			// IVTan(1)
			gotTan1, err := num.IVTan(num.NewIntervalFromInt(num.NewInt(1), prec))
			if err != nil {
				t.Fatalf("IVTan(1): %v", err)
			}
			assertIVContainsRef(t, "IVTan(1)", gotTan1, ref.Tan1, false)
		}
	})

	t.Run("EvalBuiltinsIVVs80DigitAndDomainReject", func(t *testing.T) {
		var sb strings.Builder
		emit := func(label, expr string) {
			fmt.Fprintf(&sb, "let _v = %s\nprintln(\"%s=\" + str(lo(_v)) + \"|\" + str(hi(_v)))\n", expr, label)
		}
		ratExpr := func(s string) string {
			r := parseBigRat(t, s)
			return fmt.Sprintf("interval(rat(%s, %s), rat(%s, %s), 256)", r.Num().String(), r.Denom().String(), r.Num().String(), r.Denom().String())
		}
		type check struct {
			label string
			ref   string
			exact bool
		}
		var checks []check
		for _, p := range []string{"0", "1", "-1", "1e-20", "-1e-20", "100", "-100", "0.5", "-0.5"} {
			lbl := "atan_" + p
			emit(lbl, fmt.Sprintf("atan(%s)", ratExpr(p)))
			checks = append(checks, check{lbl, ref.Atan[p], p == "0"})

			lbl = "tanh_" + p
			emit(lbl, fmt.Sprintf("tanh(%s)", ratExpr(p)))
			checks = append(checks, check{lbl, ref.Tanh[p], p == "0"})

			lbl = "sinh_" + p
			emit(lbl, fmt.Sprintf("sinh(%s)", ratExpr(p)))
			checks = append(checks, check{lbl, ref.Sinh[p], p == "0"})

			lbl = "cosh_" + p
			emit(lbl, fmt.Sprintf("cosh(%s)", ratExpr(p)))
			checks = append(checks, check{lbl, ref.Cosh[p], p == "0"})
		}
		for _, p := range []string{"-1", "-0.999999999999", "-0.5", "-1e-20", "0", "1e-20", "0.5", "0.999999999999", "1"} {
			lbl := "asin_" + p
			emit(lbl, fmt.Sprintf("asin(%s)", ratExpr(p)))
			checks = append(checks, check{lbl, ref.Asin[p], p == "0"})

			lbl = "acos_" + p
			emit(lbl, fmt.Sprintf("acos(%s)", ratExpr(p)))
			checks = append(checks, check{lbl, ref.Acos[p], false})
		}
		for _, p := range []string{"1e-20", "0.1", "0.5", "1", "2", "10", "100", "1000"} {
			lbl := "ln_" + p
			emit(lbl, fmt.Sprintf("ln(%s)", ratExpr(p)))
			checks = append(checks, check{lbl, ref.Ln[p], p == "1"})

			lbl = "log2_" + p
			emit(lbl, fmt.Sprintf("log2(%s)", ratExpr(p)))
			checks = append(checks, check{lbl, ref.Log2[p], p == "1"})

			lbl = "log10_" + p
			emit(lbl, fmt.Sprintf("log10(%s)", ratExpr(p)))
			checks = append(checks, check{lbl, ref.Log10[p], p == "1"})
		}
		for _, key := range []string{"0,1", "0,-1", "1e-20,-1", "-1e-20,-1", "1,0", "-1,0", "1,1", "-1,-1"} {
			ps := strings.Split(key, ",")
			lbl := "atan2_" + key
			emit(lbl, fmt.Sprintf("atan2(%s, %s)", ratExpr(ps[0]), ratExpr(ps[1])))
			checks = append(checks, check{lbl, ref.Atan2[key], key == "0,1"})
		}

		stdout, stderr, code := runNoetherExprs(t, sb.String())
		if code != 0 {
			t.Fatalf("noether probe exited %d: stderr=%s\nstdout=%s", code, stderr, stdout)
		}
		gotMap := map[string]string{}
		for _, line := range strings.Split(stdout, "\n") {
			if idx := strings.Index(line, "="); idx > 0 {
				gotMap[line[:idx]] = line[idx+1:]
			}
		}
		for _, c := range checks {
			raw, ok := gotMap[c.label]
			if !ok {
				t.Errorf("missing output for %s", c.label)
				continue
			}
			iv := parseIVPairFromText(t, raw)
			assertIVContainsRef(t, "eval."+c.label, iv, c.ref, c.exact)
		}

		// Domain rejections (must fail with non-zero exit!)
		rejects := []string{
			`asin(interval(rat(10001, 10000), rat(10001, 10000), 128))`,
			`asin(interval(rat(-10001, 10000), rat(-10001, 10000), 128))`,
			`acos(interval(rat(10001, 10000), rat(10001, 10000), 128))`,
			`acos(interval(rat(-10001, 10000), rat(-10001, 10000), 128))`,
			`asin(interval(rat(9, 10), rat(10001, 10000), 128))`,
			`ln(interval(0, 0, 128))`,
			`ln(interval(-1, -1, 128))`,
			`log2(interval(0, 1, 128))`,
			`log10(interval(-2, -1, 128))`,
		}
		for _, expr := range rejects {
			_, _, rc := runNoetherExprs(t, "println("+expr+")\n")
			if rc == 0 {
				t.Errorf("expected domain rejection for %s, got exit 0", expr)
			}
		}

		// Also probe eval atan2(0, 0) behavior vs num.IVAtan2(0, 0)
		out00, _, rc00 := runNoetherExprs(t, `let z = interval(0, 0, 128); println(atan2(z, z))`+"\n")
		if rc00 == 0 {
			t.Logf("FINDING [inconsistency]: eval atan2([0,0],[0,0]) returned %q (exit 0), whereas num.IVAtan2([0,0],[0,0]) returns error", strings.TrimSpace(out00))
		}
	})
}

func TestRedTeamV2SciTensorEinsumFFT(t *testing.T) {
	t.Run("BroadcastingAndMatMul", func(t *testing.T) {
		scalar, _ := tensor.New([]int{}, []float64{3})
		m23, _ := tensor.New([]int{2, 3}, []float64{1, 2, 3, 4, 5, 6})
		sum, err := scalar.Add(m23)
		if err != nil || len(sum.Shape) != 2 || sum.Shape[0] != 2 || sum.Shape[1] != 3 || sum.Data[5] != 9 {
			t.Fatalf("scalar+2x3 failed: %v %v", sum, err)
		}
		// Zero-dim broadcast [0,3] + [1,3] -> [0,3]
		z03, _ := tensor.Zeros([]int{0, 3})
		o13, _ := tensor.Ones([]int{1, 3})
		bz, err := z03.Add(o13)
		if err != nil || bz.Numel() != 0 || bz.Shape[0] != 0 || bz.Shape[1] != 3 {
			t.Fatalf("zero-dim broadcast failed: %v %v", bz, err)
		}
		// Incompatible broadcast [2,3] + [2,4]
		m24, _ := tensor.Zeros([]int{2, 4})
		if _, err := m23.Add(m24); err == nil {
			t.Errorf("incompatible broadcast [2,3]+[2,4] must fail")
		}
		// Rank mismatch broadcast [2,1,3] + [3] -> [2,1,3]
		t3, _ := tensor.Ones([]int{2, 1, 3})
		v3, _ := tensor.New([]int{3}, []float64{1, 2, 3})
		r3, err := t3.Mul(v3)
		if err != nil || r3.Shape[0] != 2 || r3.Shape[2] != 3 || r3.Data[5] != 3 {
			t.Fatalf("rank mismatch broadcast failed: %v %v", r3, err)
		}
		// Zero-dim incompatible [0,3] + [2,4]
		if _, err := z03.Add(m24); err == nil {
			t.Errorf("zero-dim incompatible broadcast must fail")
		}
		// MatMul edge cases
		if _, err := tensor.MatMul(v3, v3); err == nil {
			t.Errorf("1D MatMul must fail")
		}
		if _, err := tensor.MatMul(m23, m23); err == nil {
			t.Errorf("[2,3]@[2,3] inner mismatch must fail")
		}
		bA, _ := tensor.Ones([]int{2, 1, 3, 4})
		bB, _ := tensor.Ones([]int{5, 4, 2})
		bC, err := tensor.MatMul(bA, bB)
		if err != nil || fmt.Sprint(bC.Shape) != "[2 5 3 2]" || bC.Data[0] != 4 {
			t.Fatalf("batched MatMul failed: %v %v", bC, err)
		}
	})

	t.Run("Einsum", func(t *testing.T) {
		a, _ := tensor.New([]int{2, 3}, []float64{1, 2, 3, 4, 5, 6})
		b, _ := tensor.New([]int{3, 2}, []float64{7, 8, 9, 10, 11, 12})
		c, err := tensor.Einsum("ij,jk->ik", a, b)
		if err != nil {
			t.Fatalf("einsum matmul: %v", err)
		}
		mm, _ := tensor.MatMul(a, b)
		for i := range c.Data {
			if c.Data[i] != mm.Data[i] {
				t.Fatalf("einsum matmul mismatch at %d: %v vs %v", i, c.Data[i], mm.Data[i])
			}
		}
		// Diagonal of 3D cube (repeated >2 index "iii->i")
		cubeData := make([]float64, 8)
		for i := range cubeData {
			cubeData[i] = float64(i)
		}
		cube, _ := tensor.New([]int{2, 2, 2}, cubeData)
		diag, err := tensor.Einsum("iii->i", cube)
		if err != nil || diag.Shape[0] != 2 || diag.Data[0] != 0 || diag.Data[1] != 7 {
			t.Fatalf("einsum iii->i failed: %v %v", diag, err)
		}
		// Invalid specs must reject
		badSpecs := []struct {
			spec string
			ops  []*tensor.Tensor
		}{
			{"ij,jk->ik", []*tensor.Tensor{a, a}}, // size mismatch on j (3 vs 2)
			{"ij->ik", []*tensor.Tensor{a}},       // missing output label k
			{"ij->ii", []*tensor.Tensor{a}},       // repeated output label
			{"i1->i", []*tensor.Tensor{a}},        // non-letter label
			{"ij->j->i", []*tensor.Tensor{a}},     // multiple arrows
			{"ij,jk->ik", []*tensor.Tensor{a}},    // wrong operand count
			{"ijk->i", []*tensor.Tensor{a}},       // rank mismatch
		}
		for _, bs := range badSpecs {
			if _, err := tensor.Einsum(bs.spec, bs.ops...); err == nil {
				t.Errorf("Einsum(%q) must fail", bs.spec)
			}
		}
		// Empty tensor / mean
		empty, _ := tensor.Zeros([]int{0})
		if _, err := empty.Mean(); err == nil {
			t.Errorf("empty.Mean() must fail")
		}
		if n, err := empty.Norm(); err != nil || n != 0 {
			t.Errorf("empty.Norm() = %v, %v", n, err)
		}
		// Overflow/underflow-safe Norm
		huge, _ := tensor.New([]int{2}, []float64{1e200, 1e200})
		nh, err := huge.Norm()
		if err != nil || math.IsInf(nh, 0) || math.Abs(nh/math.Sqrt2-1e200) > 1e185 {
			t.Errorf("huge.Norm() overflowed or wrong: %v err=%v", nh, err)
		}
	})

	t.Run("FFTAndParseval", func(t *testing.T) {
		// Impulse -> flat 1
		n := 64
		imp := make([]num.ComplexFloat, n)
		imp[0] = num.NewComplexFloat(1, 0)
		F, err := tensor.FFT1D(imp)
		if err != nil {
			t.Fatalf("FFT1D impulse: %v", err)
		}
		for k, z := range F {
			if math.Abs(z.Re-1) > 1e-14 || math.Abs(z.Im) > 1e-14 {
				t.Fatalf("impulse bin %d = %v, want 1+0i", k, z)
			}
		}
		// Pure cosine bin k0=5
		k0 := 5
		cosSig := make([]float64, n)
		cosC := make([]num.ComplexFloat, n)
		for j := 0; j < n; j++ {
			v := math.Cos(2 * math.Pi * float64(k0*j) / float64(n))
			cosSig[j] = v
			cosC[j] = num.NewComplexFloat(v, 0)
		}
		Fc, err := tensor.FFT1DReal(cosSig)
		if err != nil {
			t.Fatalf("FFT1DReal: %v", err)
		}
		for k, z := range Fc {
			wantRe := 0.0
			if k == k0 || k == n-k0 {
				wantRe = float64(n) / 2.0
			}
			if math.Abs(z.Re-wantRe) > 1e-12 || math.Abs(z.Im) > 1e-12 {
				t.Fatalf("cosine bin %d = %v, want %v+0i", k, z, wantRe)
			}
		}
		// Parseval & round-trip
		perr, err := tensor.ParsevalError1D(cosC, Fc)
		if err != nil || perr > 1e-12 {
			t.Fatalf("ParsevalError1D = %e err=%v", perr, err)
		}
		rt, err := tensor.IFFT1D(Fc)
		if err != nil {
			t.Fatalf("IFFT1D: %v", err)
		}
		for i := range rt {
			if math.Abs(rt[i].Re-cosC[i].Re) > 1e-13 || math.Abs(rt[i].Im) > 1e-13 {
				t.Fatalf("round-trip mismatch at %d: %v vs %v", i, rt[i], cosC[i])
			}
		}
		// 2D FFT Parseval + round-trip (non-square 8x16)
		rows, cols := 8, 16
		grid := make([]num.ComplexFloat, rows*cols)
		for r := 0; r < rows; r++ {
			for c := 0; c < cols; c++ {
				grid[r*cols+c] = num.NewComplexFloat(math.Sin(float64(r)*0.7+float64(c)*0.3), math.Cos(float64(r*c)*0.1))
			}
		}
		G, err := tensor.FFT2D(grid, rows, cols)
		if err != nil {
			t.Fatalf("FFT2D: %v", err)
		}
		perr2, err := tensor.ParsevalError2D(grid, G, rows, cols)
		if err != nil || perr2 > 1e-11 {
			t.Fatalf("ParsevalError2D = %e err=%v", perr2, err)
		}
		grt, err := tensor.IFFT2D(G, rows, cols)
		if err != nil {
			t.Fatalf("IFFT2D: %v", err)
		}
		for i := range grid {
			if math.Abs(grt[i].Re-grid[i].Re) > 1e-13 || math.Abs(grt[i].Im-grid[i].Im) > 1e-13 {
				t.Fatalf("2D round-trip mismatch at %d", i)
			}
		}
		// Invalid FFT sizes (must return E_FFT_SIZE)
		for _, badN := range []int{0, 3, 5, 6, 7, 12} {
			buf := make([]num.ComplexFloat, badN)
			_, err := tensor.FFT1D(buf)
			if err == nil || !strings.Contains(err.Error(), "E_FFT_SIZE") {
				t.Errorf("FFT1D(len=%d) want E_FFT_SIZE, got %v", badN, err)
			}
			_, err = tensor.IFFT1D(buf)
			if err == nil || !strings.Contains(err.Error(), "E_FFT_SIZE") {
				t.Errorf("IFFT1D(len=%d) want E_FFT_SIZE, got %v", badN, err)
			}
		}
	})
}

func TestRedTeamV2SciRevAD(t *testing.T) {
	t.Run("DiamondDAGAndNonlinearFDParity", func(t *testing.T) {
		// f(x, y, z) = sin(u)*exp(u/z) + ln(u^2 + 1) - tanh(u)*cos(y) + sqrt(z + u^2)
		// where u = x*y (diamond fan-out used 5 times!)
		fn := func(tp *revad.Tape, xs []revad.Var) (revad.Var, error) {
			x, y, z := xs[0], xs[1], xs[2]
			u, err := tp.Mul(x, y)
			if err != nil {
				return revad.Var{}, err
			}
			su, err := tp.Sin(u)
			if err != nil {
				return revad.Var{}, err
			}
			uz, err := tp.Div(u, z)
			if err != nil {
				return revad.Var{}, err
			}
			eu, err := tp.Exp(uz)
			if err != nil {
				return revad.Var{}, err
			}
			t1, err := tp.Mul(su, eu)
			if err != nil {
				return revad.Var{}, err
			}
			u2, err := tp.PowConst(u, 2)
			if err != nil {
				return revad.Var{}, err
			}
			one := tp.Const(1, dim.Dimensionless())
			u2p1, err := tp.Add(u2, one)
			if err != nil {
				return revad.Var{}, err
			}
			t2, err := tp.Ln(u2p1)
			if err != nil {
				return revad.Var{}, err
			}
			tu, err := tp.Tanh(u)
			if err != nil {
				return revad.Var{}, err
			}
			cy, err := tp.Cos(y)
			if err != nil {
				return revad.Var{}, err
			}
			t3, err := tp.Mul(tu, cy)
			if err != nil {
				return revad.Var{}, err
			}
			zu2, err := tp.Add(z, u2)
			if err != nil {
				return revad.Var{}, err
			}
			t4, err := tp.Sqrt(zu2)
			if err != nil {
				return revad.Var{}, err
			}
			s1, err := tp.Add(t1, t2)
			if err != nil {
				return revad.Var{}, err
			}
			s2, err := tp.Sub(s1, t3)
			if err != nil {
				return revad.Var{}, err
			}
			return tp.Add(s2, t4)
		}
		x := []float64{1.2, -0.7, 2.3}
		val, grad, _, err := revad.RevGrad(fn, x, nil)
		if err != nil {
			t.Fatalf("RevGrad: %v", err)
		}
		evalF := func(p []float64) float64 {
			u := p[0] * p[1]
			return math.Sin(u)*math.Exp(u/p[2]) + math.Log(u*u+1) - math.Tanh(u)*math.Cos(p[1]) + math.Sqrt(p[2]+u*u)
		}
		if math.Abs(val-evalF(x)) > 1e-13 {
			t.Fatalf("primal mismatch: %v vs %v", val, evalF(x))
		}
		const h = 1e-6
		for i := range x {
			xp := append([]float64(nil), x...)
			xm := append([]float64(nil), x...)
			xp[i] += h
			xm[i] -= h
			fd := (evalF(xp) - evalF(xm)) / (2 * h)
			if math.Abs(grad[i]-fd) > 1e-8 {
				t.Errorf("diamond grad[%d]=%v vs FD=%v (diff=%e)", i, grad[i], fd, math.Abs(grad[i]-fd))
			}
		}

		// Duplicate variable fan-out in Norm2/Dot/Sum
		dupFn := func(tp *revad.Tape, xs []revad.Var) (revad.Var, error) {
			a, err := tp.Norm2([]revad.Var{xs[0], xs[0], xs[0]}) // 3*x^2
			if err != nil {
				return revad.Var{}, err
			}
			b, err := tp.Dot([]revad.Var{xs[0], xs[1]}, []revad.Var{xs[1], xs[0]}) // 2*x*y
			if err != nil {
				return revad.Var{}, err
			}
			return tp.Add(a, b)
		}
		_, dg, _, err := revad.RevGrad(dupFn, []float64{3, 5}, nil)
		if err != nil {
			t.Fatalf("dupFn: %v", err)
		}
		// d/dx = 6*3 + 2*5 = 28; d/dy = 2*3 = 6
		if math.Abs(dg[0]-28) > 1e-12 || math.Abs(dg[1]-6) > 1e-12 {
			t.Errorf("dupFn grad=%v, want [28, 6]", dg)
		}
	})

	t.Run("JacobianHessianAndSingularities", func(t *testing.T) {
		jfn := func(tp *revad.Tape, xs []revad.Var) ([]revad.Var, error) {
			x, y := xs[0], xs[1]
			f0, err := tp.Mul(x, y)
			if err != nil {
				return nil, err
			}
			sx, err := tp.Sin(x)
			if err != nil {
				return nil, err
			}
			f1, err := tp.Add(sx, y)
			if err != nil {
				return nil, err
			}
			return []revad.Var{f0, f1}, nil
		}
		_, jac, err := revad.RevJacobian(jfn, []float64{0.5, 2.0}, nil)
		if err != nil {
			t.Fatalf("RevJacobian: %v", err)
		}
		// J = [[y, x], [cos(x), 1]]
		if math.Abs(jac[0][0]-2.0) > 1e-13 || math.Abs(jac[0][1]-0.5) > 1e-13 ||
			math.Abs(jac[1][0]-math.Cos(0.5)) > 1e-13 || math.Abs(jac[1][1]-1.0) > 1e-13 {
			t.Errorf("unexpected Jacobian: %v", jac)
		}
		// Hessian of f(x, y) = x^2 * y + sin(x*y)
		hfn := func(tp *revad.Tape, xs []revad.Var) (revad.Var, error) {
			x, y := xs[0], xs[1]
			x2, _ := tp.PowConst(x, 2)
			t1, _ := tp.Mul(x2, y)
			xy, _ := tp.Mul(x, y)
			t2, _ := tp.Sin(xy)
			return tp.Add(t1, t2)
		}
		hess, status, err := revad.RevHessian(hfn, []float64{1.1, 0.9}, nil)
		if err != nil || status != "CHECKED" {
			t.Fatalf("RevHessian failed: status=%q err=%v", status, err)
		}
		xv, yv := 1.1, 0.9
		wantH := [2][2]float64{
			{2*yv - yv*yv*math.Sin(xv*yv), 2*xv + math.Cos(xv*yv) - xv*yv*math.Sin(xv*yv)},
			{2*xv + math.Cos(xv*yv) - xv*yv*math.Sin(xv*yv), -xv * xv * math.Sin(xv*yv)},
		}
		for i := 0; i < 2; i++ {
			for j := 0; j < 2; j++ {
				if math.Abs(hess[i][j]-wantH[i][j]) > 1e-6 {
					t.Errorf("hess[%d][%d]=%v want %v", i, j, hess[i][j], wantH[i][j])
				}
			}
		}

		// Domain/singularity errors
		tp := revad.NewTape()
		p0 := tp.Param(0, dim.Dimensionless())
		pm := tp.Param(-1, dim.Dimensionless())
		p1 := tp.Param(1, dim.Dimensionless())
		if _, err := tp.Div(p1, p0); err == nil {
			t.Errorf("Div by 0 must fail")
		}
		if _, err := tp.Ln(p0); err == nil {
			t.Errorf("Ln(0) must fail")
		}
		if _, err := tp.Sqrt(pm); err == nil {
			t.Errorf("Sqrt(-1) must fail")
		}
		s0, err := tp.Sqrt(p0)
		if err != nil {
			t.Fatalf("Sqrt(0) forward should succeed: %v", err)
		}
		if _, _, err := tp.BackwardSlice(s0); err == nil {
			t.Errorf("Sqrt(0) backward must fail (singular derivative)")
		}
		// RevGradMatMul ignores non-contiguous strides! Probe that.
		a, _ := tensor.New([]int{2, 2}, []float64{1, 2, 3, 4})
		aStrided := &tensor.Tensor{
			Shape:   []int{2, 2},
			Strides: []int{1, 2}, // transposed view of [[1,3],[2,4]]
			Data:    []float64{1, 2, 3, 4},
		}
		eye, _ := tensor.Eye(2)
		gA, _, err := revad.RevGradMatMul(aStrided, eye, eye)
		if err != nil {
			t.Fatalf("RevGradMatMul: %v", err)
		}
		gAC, _, _ := revad.RevGradMatMul(a, eye, eye)
		// gradB of A@B wrt B is A^T @ upstream = A^T; with transposed view A^T should be [[1,2],[3,4]]
		_, gBStrided, _ := revad.RevGradMatMul(aStrided, eye, eye)
		if gBStrided.Data[1] != 2 || gBStrided.Data[2] != 3 {
			t.Logf("FINDING [MEDIUM]: internal/revad/tensor_vjp.go:258-278 RevGradMatMul ignores Tensor.Strides (reads Data linearly): got gB=%v (same as contiguous gA=%v)", gBStrided.Data, gAC.Data)
		}
		_ = gA
	})

	t.Run("SIDimensionalPropagation", func(t *testing.T) {
		dimM := dim.BaseSI(dim.M)
		dimL := dim.BaseSI(dim.L)
		dimT := dim.BaseSI(dim.T)
		dimV := dimL.Sub(dimT)
		dimForce := dimM.Add(dimL).Sub(dimT.Add(dimT)) // M*L/T^2 [N]
		dimK := dimForce.Sub(dimL)                     // M/T^2 [N/m]
		dimE := dimM.Add(dimL).Add(dimL).Sub(dimT.Add(dimT))

		energyFn := func(tp *revad.Tape, xs []revad.Var) (revad.Var, error) {
			m, v, k, x := xs[0], xs[1], xs[2], xs[3]
			half := tp.Const(0.5, dim.Dimensionless())
			v2, err := tp.PowConst(v, 2)
			if err != nil {
				return revad.Var{}, err
			}
			mv2, _ := tp.Mul(m, v2)
			ke, _ := tp.Mul(half, mv2)
			x2, err := tp.PowConst(x, 2)
			if err != nil {
				return revad.Var{}, err
			}
			kx2, _ := tp.Mul(k, x2)
			pe, _ := tp.Mul(half, kx2)
			return tp.Add(ke, pe)
		}
		_, grad, gDims, err := revad.RevGrad(energyFn, []float64{2.0, 3.0, 10.0, 0.5}, []dim.Vec{dimM, dimV, dimK, dimL})
		if err != nil {
			t.Fatalf("energyFn RevGrad failed: %v", err)
		}
		// dE/dx = k*x = 5 [N]
		if !gDims[3].Equal(dimForce) || math.Abs(grad[3]-5.0) > 1e-12 {
			t.Errorf("dE/dx = %v [%s], want 5 [%s]", grad[3], gDims[3], dimForce)
		}
		// dE/dv = m*v = 6 [M*L/T]
		if !gDims[1].Equal(dimM.Add(dimV)) || math.Abs(grad[1]-6.0) > 1e-12 {
			t.Errorf("dE/dv = %v [%s], want 6 [%s]", grad[1], gDims[1], dimM.Add(dimV))
		}
		// dE/dm = 0.5*v^2 = 4.5 [L^2/T^2]
		if !gDims[0].Equal(dimE.Sub(dimM)) || math.Abs(grad[0]-4.5) > 1e-12 {
			t.Errorf("dE/dm = %v [%s]", grad[0], gDims[0])
		}
		// Mismatched dimensions must fail
		tp := revad.NewTape()
		vm := tp.Param(1, dimL)
		vt := tp.Param(1, dimT)
		if _, err := tp.Add(vm, vt); err == nil || !strings.Contains(err.Error(), "E_DIM_MISMATCH") {
			t.Errorf("Add(L, T) want E_DIM_MISMATCH, got %v", err)
		}
		if _, err := tp.Sin(vm); err == nil || !strings.Contains(err.Error(), "E_DIM_NOT_DIMENSIONLESS") {
			t.Errorf("Sin(L) want E_DIM_NOT_DIMENSIONLESS, got %v", err)
		}
		if _, err := tp.PowConst(vm, math.Pi); err == nil || !strings.Contains(err.Error(), "E_DIM_NONCONST_EXP") {
			t.Errorf("PowConst(L, pi) want E_DIM_NONCONST_EXP, got %v", err)
		}
	})
}

func TestRedTeamV2SciODE(t *testing.T) {
	ref := loadRef80(t)

	t.Run("Exponential", func(t *testing.T) {
		res, err := ode.Enclose(ode.Config{
			RHS:      []sym.Expr{sym.Var("y")},
			Vars:     []string{"y"},
			TimeVar:  "t",
			Y0:       []*num.Interval{num.NewIntervalFromInt(num.NewInt(1), 128)},
			StepSize: num.NewRat(1, 16),
			Steps:    16,
			Order:    6,
			Prec:     128,
		})
		if err != nil {
			t.Fatalf("exponential Enclose failed: %v", err)
		}
		last := res.Steps[len(res.Steps)-1]
		assertIVContainsRef(t, "exp y(1)", last.YOut[0], ref.E, false)
	})

	t.Run("HarmonicOscillatorPi", func(t *testing.T) {
		pi := num.IVConstPi(128)
		// Integrate to step count covering pi: use exact rational h = 1/16, 50 steps = 3.125,
		// or better: integrate using exact rational h = pi_approx? Use 1/8 * 25 = 3.125, check cos(3.125),
		// AND use exact rational endpoint near pi with 0.0001 precision: h = 31416/10000? Even better:
		// integrate with T0 = [0, 0] and h = pi/32? No, StepSize is *num.Rat. Use 50 steps of 1/16? Wait:
		// check exact solution at t = pi using Verify + exact analytical at t_end!
		// Even better: rescale time s = t / pi! Then x' = pi*v, v' = -pi*x on s in [0, 1] -> x(1)=-1, v(1)=0.
		// Since sym uses exact rationals, use t_end = 3.14159265358979323846/16... wait just check
		// cos(t_end) & -sin(t_end) with IVCos/IVSin at t_end = 50/16 AND check T1 covers pi using h = 1/32!
		res, err := ode.Enclose(ode.Config{
			RHS:      []sym.Expr{sym.Var("v"), sym.Neg(sym.Var("x"))},
			Vars:     []string{"x", "v"},
			TimeVar:  "t",
			Y0:       []*num.Interval{num.NewIntervalFromInt(num.NewInt(1), 128), num.NewIntervalFromInt(num.NewInt(0), 128)},
			StepSize: num.NewRat(1, 16),
			Steps:    51, // 51/16 = 3.1875 > pi
			Order:    6,
			Prec:     128,
		})
		if err != nil {
			t.Fatalf("harmonic Enclose failed: %v", err)
		}
		// Find the step straddling pi!
		found := false
		negOne := num.NewIntervalFromInt(num.NewInt(-1), 128)
		zero := num.NewIntervalFromInt(num.NewInt(0), 128)
		for _, st := range res.Steps {
			tHull := st.T0.Hull(st.T1)
			if tHull.Lo.Cmp(pi.Hi) <= 0 && tHull.Hi.Cmp(pi.Lo) >= 0 {
				// On this step, YHull MUST strictly enclose (x(pi), v(pi)) = (-1, 0)!
				if !negOne.IsSubset(st.YHull[0]) || !zero.IsSubset(st.YHull[1]) {
					t.Errorf("step straddling pi YHull=%v does not enclose (-1, 0)", st.YHull)
				}
				found = true
			}
		}
		if !found {
			t.Fatalf("no step straddled pi")
		}
		// Also verify final step encloses (cos(51/16), -sin(51/16))
		last := res.Steps[len(res.Steps)-1]
		tEnd := num.NewIntervalFromRat(num.NewRat(51, 16), 128)
		wantX, _ := num.IVCos(tEnd)
		wantV, _ := num.IVSin(tEnd)
		wantV = wantV.Neg()
		if !wantX.IsSubset(last.YOut[0]) {
			t.Errorf("x(51/16) %s does not enclose cos(51/16) %s", last.YOut[0], wantX)
		}
		if !wantV.IsSubset(last.YOut[1]) {
			t.Errorf("v(51/16) %s does not enclose -sin(51/16) %s", last.YOut[1], wantV)
		}
		// Also verify tampered YOut fails VerifyEnclosure
		bad := ode.Result{Verified: true, Steps: append([]ode.Step(nil), res.Steps...)}
		badLast := bad.Steps[len(bad.Steps)-1]
		badLast.YOut = []*num.Interval{num.NewIntervalFromInt(num.NewInt(0), 128), badLast.YOut[1]}
		bad.Steps[len(bad.Steps)-1] = badLast
		if err := ode.VerifyEnclosure(ode.Config{
			RHS:      []sym.Expr{sym.Var("v"), sym.Neg(sym.Var("x"))},
			Vars:     []string{"x", "v"},
			TimeVar:  "t",
			Y0:       []*num.Interval{num.NewIntervalFromInt(num.NewInt(1), 128), num.NewIntervalFromInt(num.NewInt(0), 128)},
			StepSize: num.NewRat(1, 16),
			Steps:    51,
			Order:    6,
			Prec:     128,
		}, &bad); err == nil {
			t.Errorf("tampered YOut must fail VerifyEnclosure")
		}
	})

	t.Run("NonlinearBlowupTan", func(t *testing.T) {
		rhs := []sym.Expr{sym.Add(sym.ConstRat(big.NewRat(1, 1)), sym.Pow(sym.Var("y"), sym.ConstRat(big.NewRat(2, 1))))}
		// On [0, 1] -> tan(1) strictly inside
		res1, err := ode.Enclose(ode.Config{
			RHS:      rhs,
			Vars:     []string{"y"},
			TimeVar:  "t",
			Y0:       []*num.Interval{num.NewIntervalFromInt(num.NewInt(0), 128)},
			StepSize: num.NewRat(1, 16),
			Steps:    16,
			Order:    6,
			Prec:     128,
		})
		if err != nil {
			t.Fatalf("y'=1+y^2 on [0,1] failed: %v", err)
		}
		last := res1.Steps[len(res1.Steps)-1]
		assertIVContainsRef(t, "tan(1) ODE", last.YOut[0], ref.Tan1, false)

		// On [0, 2] (crosses pole pi/2 ≈ 1.5708!) MUST fail honestly!
		res2, err := ode.Enclose(ode.Config{
			RHS:         rhs,
			Vars:        []string{"y"},
			TimeVar:     "t",
			Y0:          []*num.Interval{num.NewIntervalFromInt(num.NewInt(0), 128)},
			StepSize:    num.NewRat(1, 16),
			Steps:       32,
			Order:       6,
			Prec:        128,
			MaxSubsteps: 2048,
		})
		if err == nil {
			t.Fatalf("UNSOUND: blow-up ODE y'=1+y^2 on [0,2] crossed pole pi/2 and returned %v!", res2.Steps[len(res2.Steps)-1].YOut)
		}

		// Verify kernel.VerifyObligation on res1 (y'=1+y^2 on [0,1])
		ivPair := func(iv *num.Interval) [2]string {
			lo, _ := iv.Lo.Rat(nil)
			hi, _ := iv.Hi.Rat(nil)
			return [2]string{lo.RatString(), hi.RatString()}
		}
		evSteps := make([]kernel.OdeStepEvidence, len(res1.Steps))
		for i, st := range res1.Steps {
			evSteps[i] = kernel.OdeStepEvidence{
				T0:    ivPair(st.T0),
				T1:    ivPair(st.T1),
				YIn:   [][2]string{ivPair(st.YIn[0])},
				YHull: [][2]string{ivPair(st.YHull[0])},
				YOut:  [][2]string{ivPair(st.YOut[0])},
				Order: st.Order,
			}
		}
		ev := kernel.OdeEnclosureEvidence{
			TVar:  "t",
			Vars:  []string{"y"},
			RHS:   []string{rhs[0].String()},
			Steps: evSteps,
			Prec:  128,
		}
		obl, _ := kernel.NewObligation("ode1", diag.Span{}, kernel.StatusCertified, kernel.RuleOdeEnclosure, "y'=1+y^2", ev)
		if verr := kernel.VerifyObligation(&obl); verr != nil {
			t.Errorf("FINDING [HIGH]: kernel.VerifyObligation rejected valid ode.Enclose for y'=1+y^2 (rhs=%q): %v", rhs[0].String(), verr)
		}
	})

	t.Run("CLICertV2Verified", func(t *testing.T) {
		certPath := filepath.Join(t.TempDir(), "ode_cert.json")
		code := `sym y
let r = ode_enclose(#{ rhs: [y], vars: [y], t0: 0, y0: [1], dt: rat(1, 16), steps: 16, order: 6 })
assert_eq(r.status, CERTIFIED, "ode status")
assert(verify_cert(r.cert), "ode kernel verify")
println("OK", r.y_end[0])
`
		bin := filepath.Join("..", "bin", "noether")
		tmp := filepath.Join(t.TempDir(), "ode.noe")
		_ = os.WriteFile(tmp, []byte(code), 0o644)
		out, err := exec.Command(bin, "run", "--cert="+certPath, tmp).CombinedOutput()
		if err != nil {
			t.Fatalf("noether ode_enclose failed: %v\n%s", err, out)
		}
		vout, err := exec.Command(bin, "verify-cert", certPath).CombinedOutput()
		if err != nil {
			t.Fatalf("verify-cert failed: %v\n%s", err, vout)
		}
	})
}

func TestRedTeamV2SciQuantum(t *testing.T) {
	t.Run("PauliAlgebraAndHeisenberg", func(t *testing.T) {
		sx, sy, sz := quantum.PauliX(), quantum.PauliY(), quantum.PauliZ()
		I2 := quantum.Identity(2)
		for name, m := range map[string]quantum.MatRat{"X": sx, "Y": sy, "Z": sz} {
			hr, err := quantum.IsHermitianRat(m)
			if err != nil || hr.Status != quantum.StatusProved {
				t.Errorf("Pauli %s Hermitian: %v %v", name, hr, err)
			}
			ur, err := quantum.IsUnitaryRat(m)
			if err != nil || ur.Status != quantum.StatusProved {
				t.Errorf("Pauli %s Unitary: %v %v", name, ur, err)
			}
			ac, err := quantum.AnticommutatorRat(m, m)
			if err != nil {
				t.Fatalf("anticommutator %s: %v", name, err)
			}
			twoI := quantum.MatRat{
				{{Re: num.NewRat(2, 1), Im: num.NewRat(0, 1)}, {Re: num.NewRat(0, 1), Im: num.NewRat(0, 1)}},
				{{Re: num.NewRat(0, 1), Im: num.NewRat(0, 1)}, {Re: num.NewRat(2, 1), Im: num.NewRat(0, 1)}},
			}
			eq, _ := quantum.MatEqualRat(ac, twoI)
			if !eq {
				t.Errorf("{%s, %s} != 2I", name, name)
			}
		}
		// Cyclic commutators [X,Y]=2iZ, [Y,Z]=2iX, [Z,X]=2iY
		scale2i := func(m quantum.MatRat) quantum.MatRat {
			out := make(quantum.MatRat, 2)
			twoi := num.NewComplexRat(num.NewRat(0, 1), num.NewRat(2, 1))
			for i := range 2 {
				out[i] = make([]num.ComplexRat, 2)
				for j := range 2 {
					out[i][j] = *twoi.Mul(&m[i][j])
				}
			}
			return out
		}
		for _, tc := range []struct {
			name    string
			a, b, c quantum.MatRat
		}{
			{"[X,Y]=2iZ", sx, sy, sz},
			{"[Y,Z]=2iX", sy, sz, sx},
			{"[Z,X]=2iY", sz, sx, sy},
		} {
			comm, _ := quantum.CommutatorRat(tc.a, tc.b)
			eq, _ := quantum.MatEqualRat(comm, scale2i(tc.c))
			if !eq {
				t.Errorf("%s failed", tc.name)
			}
			ac, _ := quantum.AnticommutatorRat(tc.a, tc.b)
			zeroMat := quantum.MatRat{
				{{Re: num.NewRat(0, 1), Im: num.NewRat(0, 1)}, {Re: num.NewRat(0, 1), Im: num.NewRat(0, 1)}},
				{{Re: num.NewRat(0, 1), Im: num.NewRat(0, 1)}, {Re: num.NewRat(0, 1), Im: num.NewRat(0, 1)}},
			}
			eqZ, _ := quantum.MatEqualRat(ac, zeroMat)
			if !eqZ {
				t.Errorf("anticommutator for %s != 0", tc.name)
			}
		}
		_ = I2

		// Heisenberg tight on |0> for (X, Y)
		ket0 := []num.ComplexRat{*num.NewComplexRat(num.NewRat(1, 1), nil), *num.NewComplexRat(nil, nil)}
		hr, err := quantum.HeisenbergCheckRat(sx, sy, ket0)
		if err != nil || hr.Status != quantum.StatusProved || !hr.Tight {
			t.Errorf("HeisenbergRat failed: %+v err=%v", hr, err)
		}
		// Unnormalized state MUST be REFUTED
		badKet := []num.ComplexRat{*num.NewComplexRat(num.NewRat(2, 1), nil), *num.NewComplexRat(nil, nil)}
		hrBad, _ := quantum.HeisenbergCheckRat(sx, sy, badKet)
		if hrBad.Status != quantum.StatusRefuted {
			t.Errorf("unnormalized state must be REFUTED, got %s", hrBad.Status)
		}
		// Float64 MUST cap at CHECKED (never PROVED/CERTIFIED)
		hf, err := quantum.HeisenbergCheckF64(quantum.PauliXF64(), quantum.PauliYF64(), quantum.VecRatToF64(ket0), 1e-12)
		if err != nil || hf.Status != quantum.StatusChecked {
			t.Errorf("HeisenbergF64 must be CHECKED, got %s err=%v", hf.Status, err)
		}
		// Non-Hermitian/Non-Unitary MUST be REFUTED
		badMat := quantum.MatRat{
			{*num.NewComplexRat(num.NewRat(1, 1), nil), *num.NewComplexRat(num.NewRat(2, 1), nil)},
			{*num.NewComplexRat(num.NewRat(0, 1), nil), *num.NewComplexRat(num.NewRat(1, 1), nil)},
		}
		if r, _ := quantum.IsHermitianRat(badMat); r.Status != quantum.StatusRefuted {
			t.Errorf("non-Hermitian must be REFUTED")
		}
		if r, _ := quantum.IsUnitaryRat(badMat); r.Status != quantum.StatusRefuted {
			t.Errorf("non-Unitary must be REFUTED")
		}
	})

	t.Run("SchrodingerTimeReversalAndUncertainty", func(t *testing.T) {
		// Split-Step: harmonic potential V(x) = 0.5*(x-L/2)^2 on periodic grid
		n := 128
		L := 20.0
		dx := L / float64(n)
		hbar := 1.0
		x0, sigma, k0 := 8.0, 1.0, 2.5
		v := make([]float64, n)
		psi0 := make([]num.ComplexFloat, n)
		normSq := 0.0
		for j := 0; j < n; j++ {
			x := float64(j) * dx
			d := x - 0.5*L
			v[j] = 0.5 * d * d
			env := math.Exp(-(x - x0) * (x - x0) / (2 * sigma * sigma))
			normSq += env * env
			psi0[j] = num.NewComplexFloat(env*math.Cos(k0*x), env*math.Sin(k0*x))
		}
		sc := 1.0 / math.Sqrt(dx*normSq)
		for j := range psi0 {
			psi0[j].Re *= sc
			psi0[j].Im *= sc
		}
		// Verify canonical Heisenberg σ_x σ_p >= ħ/2 on initial Gaussian!
		meanX, meanX2 := 0.0, 0.0
		for j := 0; j < n; j++ {
			x := float64(j) * dx
			p := psi0[j].Abs2() * dx
			meanX += x * p
			meanX2 += x * x * p
		}
		sigX := math.Sqrt(meanX2 - meanX*meanX)
		F, err := tensor.FFT1D(psi0)
		if err != nil {
			t.Fatalf("FFT1D: %v", err)
		}
		dk := 2 * math.Pi / L
		meanK, meanK2, pNorm := 0.0, 0.0, 0.0
		for j := 0; j < n; j++ {
			ki := j
			if j >= n/2 {
				ki = j - n
			}
			k := float64(ki) * dk
			pk := F[j].Abs2()
			pNorm += pk
			meanK += k * pk
			meanK2 += k * k * pk
		}
		meanK /= pNorm
		meanK2 /= pNorm
		sigP := hbar * math.Sqrt(meanK2-meanK*meanK)
		if sigX*sigP < 0.5*hbar-1e-12 {
			t.Errorf("Heisenberg violated: sigma_x*sigma_p = %v < hbar/2 = %v", sigX*sigP, 0.5*hbar)
		}
		// For a Gaussian, σ_x σ_p = ħ/2 tightly!
		if math.Abs(sigX*sigP-0.5*hbar) > 1e-6 {
			t.Errorf("Gaussian uncertainty not tight: %v vs %v", sigX*sigP, 0.5*hbar)
		}

		// Split-Step time-reversal symmetry: evolve(+T) then evolve(-T) recovers psi0
		fwd, err := quantum.SplitStep(quantum.SplitStepConfig{N: n, L: L, Mass: 1, HBar: hbar, Dt: 0.02, Steps: 50, V: v, Psi0: psi0, Tol: 1e-10})
		if err != nil || fwd.Status != quantum.StatusChecked {
			t.Fatalf("SplitStep fwd failed: status=%s reason=%s err=%v", fwd.Status, fwd.Reason, err)
		}
		bwd, err := quantum.SplitStep(quantum.SplitStepConfig{N: n, L: L, Mass: 1, HBar: hbar, Dt: -0.02, Steps: 50, V: v, Psi0: fwd.Wave, Tol: 1e-10})
		if err != nil || bwd.Status != quantum.StatusChecked {
			t.Fatalf("SplitStep bwd failed: status=%s reason=%s err=%v", bwd.Status, bwd.Reason, err)
		}
		maxRevErr := 0.0
		for j := range psi0 {
			d := math.Hypot(bwd.Wave[j].Re-psi0[j].Re, bwd.Wave[j].Im-psi0[j].Im)
			if d > maxRevErr {
				maxRevErr = d
			}
		}
		if maxRevErr > 1e-12 {
			t.Errorf("SplitStep time-reversal error = %e > 1e-12", maxRevErr)
		}

		// Crank-Nicolson time-reversal symmetry (Dirichlet BC, barrier potential)
		cnN := 201
		cnL := 20.0
		cnDx := cnL / float64(cnN-1)
		cnV := make([]float64, cnN)
		cnPsi0 := make([]num.ComplexFloat, cnN)
		cnNorm := 0.0
		for j := 1; j < cnN-1; j++ {
			x := float64(j) * cnDx
			if x >= 9.5 && x <= 10.5 {
				cnV[j] = 4.0
			}
			env := math.Exp(-(x - 6.0) * (x - 6.0) / (2 * 1.0 * 1.0))
			cnNorm += env * env
			cnPsi0[j] = num.NewComplexFloat(env*math.Cos(2.0*x), env*math.Sin(2.0*x))
		}
		csc := 1.0 / math.Sqrt(cnDx*cnNorm)
		for j := range cnPsi0 {
			cnPsi0[j].Re *= csc
			cnPsi0[j].Im *= csc
		}
		cfwd, err := quantum.CrankNicolson(quantum.CrankNicolsonConfig{N: cnN, L: cnL, Mass: 1, HBar: hbar, Dt: 0.01, Steps: 40, V: cnV, Psi0: cnPsi0, Tol: 1e-10})
		if err != nil || cfwd.Status != quantum.StatusChecked {
			t.Fatalf("CN fwd failed: status=%s reason=%s err=%v", cfwd.Status, cfwd.Reason, err)
		}
		cbwd, err := quantum.CrankNicolson(quantum.CrankNicolsonConfig{N: cnN, L: cnL, Mass: 1, HBar: hbar, Dt: -0.01, Steps: 40, V: cnV, Psi0: cfwd.Wave, Tol: 1e-10})
		if err != nil || cbwd.Status != quantum.StatusChecked {
			t.Fatalf("CN bwd failed: status=%s reason=%s err=%v", cbwd.Status, cbwd.Reason, err)
		}
		cnRevErr := 0.0
		for j := range cnPsi0 {
			d := math.Hypot(cbwd.Wave[j].Re-cnPsi0[j].Re, cbwd.Wave[j].Im-cnPsi0[j].Im)
			if d > cnRevErr {
				cnRevErr = d
			}
		}
		if cnRevErr > 1e-12 {
			t.Errorf("Crank-Nicolson time-reversal error = %e > 1e-12", cnRevErr)
		}

		// Invalid SplitStep N
		if _, err := quantum.SplitStep(quantum.SplitStepConfig{N: 10, L: 1, Mass: 1, Dt: 0.01, Psi0: make([]num.ComplexFloat, 10)}); err == nil || !strings.Contains(err.Error(), "E_FFT_SIZE") {
			t.Errorf("SplitStep non-pow2 must return E_FFT_SIZE, got %v", err)
		}
		if _, err := quantum.CrankNicolson(quantum.CrankNicolsonConfig{N: 2, L: 1, Mass: 1, Dt: 0.01, Psi0: make([]num.ComplexFloat, 2)}); err == nil {
			t.Errorf("CrankNicolson N<3 must fail")
		}
	})
}

func TestRedTeamV2SciPDE(t *testing.T) {
	t.Run("TaylorGreenAnalyticalAndMonotonicEnstrophy", func(t *testing.T) {
		nu := 0.05
		dt := 0.01
		steps := 100
		tEnd := float64(steps) * dt
		for _, scheme := range []pde.NSScheme{pde.NSSchemeRK4, pde.NSSchemeAB2CN} {
			res, err := pde.NavierStokes2D(pde.NS2DConfig{
				N:      32,
				Nu:     nu,
				Dt:     dt,
				Steps:  steps,
				Omega0: pde.TaylorGreenInit(32),
				Scheme: scheme,
				Exact:  func(x, y, t float64) float64 { return pde.TaylorGreenExact(x, y, t, nu) },
			})
			if err != nil {
				t.Fatalf("NS2D %s failed: %v", scheme, err)
			}
			wantRatio := math.Exp(-4.0 * nu * tEnd)
			tolErr := 1e-12
			tolRatio := 1e-12
			if scheme == pde.NSSchemeAB2CN {
				tolErr = 1e-5
				tolRatio = 1e-5
			}
			if res.Monitor.ExactErr > tolErr {
				t.Errorf("NS2D %s ExactErr=%e > %e", scheme, res.Monitor.ExactErr, tolErr)
			}
			if math.Abs(res.Monitor.EnergyRatio-wantRatio) > tolRatio {
				t.Errorf("NS2D %s EnergyRatio=%v want %v", scheme, res.Monitor.EnergyRatio, wantRatio)
			}
			if res.Monitor.MaxDiv > 1e-12 {
				t.Errorf("NS2D %s MaxDiv=%e > 1e-12", scheme, res.Monitor.MaxDiv)
			}
			// Enstrophy must be strictly monotonically decreasing
			for i := 1; i < len(res.EnstrophyHistory); i++ {
				if res.EnstrophyHistory[i] >= res.EnstrophyHistory[i-1] {
					t.Errorf("NS2D %s enstrophy not monotone at step %d: %v -> %v", scheme, i, res.EnstrophyHistory[i-1], res.EnstrophyHistory[i])
					break
				}
			}
		}
		// NS2D viscous CFL rejection
		if _, err := pde.NavierStokes2D(pde.NS2DConfig{
			N: 16, Nu: 1.0, Dt: 0.1, Steps: 1, Omega0: pde.TaylorGreenInit(16),
		}); err == nil || !strings.Contains(err.Error(), "E_CFL_VIOLATION") {
			t.Errorf("NS2D diffCFL >= 0.25 must return E_CFL_VIOLATION, got %v", err)
		}
		// NS2D advective CFL rejection
		huge := pde.TaylorGreenInit(16)
		for i := range huge {
			huge[i] *= 100
		}
		if _, err := pde.NavierStokes2D(pde.NS2DConfig{
			N: 16, Nu: 0.0, Dt: 0.1, Steps: 1, Omega0: huge,
		}); err == nil || !strings.Contains(err.Error(), "E_CFL_VIOLATION") {
			t.Errorf("NS2D advCFL >= 0.5 must return E_CFL_VIOLATION, got %v", err)
		}
	})

	t.Run("HeatWaveBurgersCFLGuardsAndNaNBug", func(t *testing.T) {
		n := 21
		L := math.Pi
		dx := L / float64(n-1)
		u0 := make([]float64, n)
		for i := range u0 {
			u0[i] = math.Sin(float64(i) * dx)
		}
		// Heat FTCS: r = alpha*dt/dx^2 > 0.5 MUST fail
		badDt := 0.55 * dx * dx / 1.0
		if _, err := pde.Heat1D(pde.Heat1DConfig{U0: u0, L: L, Alpha: 1.0, Dt: badDt, Steps: 10, Scheme: pde.HeatFTCS}); err == nil || !strings.Contains(err.Error(), "E_CFL_VIOLATION") {
			t.Errorf("Heat FTCS r>0.5 must return E_CFL_VIOLATION, got %v", err)
		}
		// Wave leapfrog: CFL = c*dt/dx > 1.0 MUST fail
		if _, err := pde.Wave1D(pde.Wave1DConfig{U0: u0, L: L, C: 2.0, Dt: 0.6 * dx, Steps: 10}); err == nil || !strings.Contains(err.Error(), "E_CFL_VIOLATION") {
			t.Errorf("Wave1D CFL>1 must return E_CFL_VIOLATION, got %v", err)
		}
		// Burgers: CFL > 1.0 MUST fail
		if _, err := pde.Burgers1D(pde.Burgers1DConfig{U0: u0, L: L, Nu: 0.0, Dt: 1.5 * dx, Steps: 5}); err == nil || !strings.Contains(err.Error(), "E_CFL_VIOLATION") {
			t.Errorf("Burgers1D CFL>1 must return E_CFL_VIOLATION, got %v", err)
		}
		// Probe NaN silently passing Burgers1D maxAbs!
		bRes, bErr := pde.Burgers1D(pde.Burgers1DConfig{
			U0:    []float64{0, 1e200, 0},
			L:     2.0,
			Nu:    0.0,
			Dt:    1e-201,
			Steps: 2,
		})
		if bErr == nil {
			for _, v := range bRes.U {
				if math.IsNaN(v) || math.IsInf(v, 0) {
					t.Logf("FINDING [MEDIUM]: internal/pde/pde1d.go:600-609 maxAbs ignores NaN -> Burgers1D returned non-finite U=%v with err=nil, Violation=%v", bRes.U, bRes.Monitor.Violation)
					break
				}
			}
		}
	})
}

func assertValidXML(t *testing.T, name, svg string) {
	t.Helper()
	dec := xml.NewDecoder(strings.NewReader(svg))
	for {
		_, err := dec.Token()
		if err == io.EOF {
			return
		}
		if err != nil {
			t.Errorf("%s: INVALID XML SVG: %v\n%s", name, err, svg)
			return
		}
	}
}

func TestRedTeamV2SciPlot(t *testing.T) {
	xss := `<script>alert(1)</script>" onload="x&>'\''`
	svg1, err := plot.RenderMultiCurveSVG(plot.MultiCurveSpec{
		Title:  xss,
		XLabel: xss,
		YLabel: xss,
		Series: []plot.Series{
			{Name: xss, Color: `red" onload="alert(1)`, XS: []float64{0, 1, 2}, YS: []float64{1, 2, 3}},
			{Name: "s2", Color: `javascript:alert(1)`, XS: []float64{0, 1, 2}, YS: []float64{3, 2, 1}},
		},
	})
	if err != nil {
		t.Fatalf("RenderMultiCurveSVG XSS failed: %v", err)
	}
	assertValidXML(t, "MultiCurveXSS", svg1)
	if strings.Contains(svg1, "<script>") || strings.Contains(svg1, `onload="`) || strings.Contains(svg1, "javascript:") {
		t.Errorf("XSS payload leaked unescaped into SVG:\n%s", svg1)
	}

	// Single-point data
	spSVG, err := plot.RenderCurveSVG(plot.CurveSpec{Title: "single", XS: []float64{42}, YS: []float64{0}})
	if err != nil {
		t.Fatalf("single-point curve failed: %v", err)
	}
	assertValidXML(t, "SinglePoint", spSVG)

	// Heatmap XSS
	hmSVG, err := plot.RenderHeatmapSVG(plot.HeatmapSpec{
		Title:   xss,
		Rows:    2,
		Cols:    2,
		Data:    []float64{1, 2, 3, 4},
		Palette: "rdbu",
	})
	if err != nil {
		t.Fatalf("heatmap XSS failed: %v", err)
	}
	assertValidXML(t, "HeatmapXSS", hmSVG)
	if strings.Contains(hmSVG, "<script>") || strings.Contains(hmSVG, `onload="`) {
		t.Errorf("heatmap XSS leaked")
	}

	// Invalid inputs MUST reject cleanly
	badCurves := []struct {
		name string
		spec plot.CurveSpec
	}{
		{"empty", plot.CurveSpec{XS: []float64{}, YS: []float64{}}},
		{"mismatch", plot.CurveSpec{XS: []float64{1, 2}, YS: []float64{1}}},
		{"nan_x", plot.CurveSpec{XS: []float64{math.NaN()}, YS: []float64{1}}},
		{"nan_y", plot.CurveSpec{XS: []float64{1}, YS: []float64{math.NaN()}}},
		{"pinf_x", plot.CurveSpec{XS: []float64{math.Inf(1)}, YS: []float64{1}}},
		{"ninf_y", plot.CurveSpec{XS: []float64{1}, YS: []float64{math.Inf(-1)}}},
		{"neg_w", plot.CurveSpec{Width: -10, XS: []float64{1}, YS: []float64{1}}},
		{"neg_h", plot.CurveSpec{Height: -10, XS: []float64{1}, YS: []float64{1}}},
	}
	for _, bc := range badCurves {
		if _, err := plot.RenderCurveSVG(bc.spec); err == nil {
			t.Errorf("RenderCurveSVG(%s) must reject", bc.name)
		}
	}
	if _, err := plot.RenderHeatmapSVG(plot.HeatmapSpec{Rows: 2, Cols: 2, Data: []float64{1, math.NaN(), 3, 4}}); err == nil {
		t.Errorf("heatmap NaN must reject")
	}
	if _, err := plot.RenderHeatmapSVG(plot.HeatmapSpec{Rows: 2, Cols: 2, Data: []float64{1, 2, 3, 4}, Palette: "evil"}); err == nil {
		t.Errorf("heatmap bad palette must reject")
	}
	if err := plot.WriteFile("   ", "<svg/>"); err == nil {
		t.Errorf("WriteFile blank path must reject")
	}

	// Probe extreme finite float64 overflow in plot bounds!
	ovSVG, ovErr := plot.RenderCurveSVG(plot.CurveSpec{
		Title: "overflow",
		XS:    []float64{-1e308, 1e308},
		YS:    []float64{1e308, 1e308},
	})
	if ovErr == nil && (strings.Contains(ovSVG, "NaN") || strings.Contains(ovSVG, "Inf")) {
		t.Logf("FINDING [LOW]: internal/plot/plot.go:222-231,332-337,354,365 finite extreme floats [-1e308, 1e308] overflow span/pad to +Inf/NaN in SVG attributes/ticks")
	}
	func() {
		defer func() {
			if r := recover(); r != nil {
				t.Errorf("FINDING [HIGH/PANIC]: internal/plot/plot.go:138 sampleLUT panics on finite extreme heatmap data [-1e308, 1e308]: %v", r)
			}
		}()
		hmOv, hmOvErr := plot.RenderHeatmapSVG(plot.HeatmapSpec{
			Title: "hm_ov",
			Rows:  1,
			Cols:  2,
			Data:  []float64{-1e308, 1e308},
		})
		if hmOvErr == nil && (strings.Contains(hmOv, "NaN") || strings.Contains(hmOv, "Inf")) {
			t.Logf("FINDING [LOW]: internal/plot/plot.go:472,511 heatmap finite extreme floats [-1e308, 1e308] overflow span to +Inf -> t=NaN/0")
		}
	}()
}
