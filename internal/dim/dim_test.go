package dim

import (
	"math/big"
	"testing"
)

func TestVecArithmeticAndCanonical(t *testing.T) {
	dimL := BaseSI(L)
	dimM := BaseSI(M)
	dimT := BaseSI(T)

	// Energy = M * L^2 * T^-2
	energy := dimM.Add(dimL.Scale(big.NewRat(2, 1))).Sub(dimT.Scale(big.NewRat(2, 1)))
	if energy.IsDimensionless() {
		t.Fatal("energy should not be dimensionless")
	}
	if got := energy.String(); got != "M^1 L^2 T^-2" {
		t.Fatalf("energy.String() = %q, want %q", got, "M^1 L^2 T^-2")
	}

	// Velocity = L / T
	vel := dimL.Sub(dimT)
	// Momentum = M * L / T
	mom := dimM.Add(vel)
	// Force = dp / dt = M * L / T^2
	force := mom.Sub(dimT)
	if got := force.String(); got != "M^1 L^1 T^-2" {
		t.Fatalf("force.String() = %q, want %q", got, "M^1 L^1 T^-2")
	}
	// Work = Force * Distance == Energy
	work := force.Add(dimL)
	if !work.Equal(energy) {
		t.Fatalf("work (%s) != energy (%s)", work, energy)
	}
	if diff := work.Diff(energy); diff != nil {
		t.Fatalf("expected nil diff for equal dims, got %v", diff)
	}

	// Kepler bug: dropping m leaves G*M/r = L^2 T^-2
	keplerBug := dimL.Scale(big.NewRat(2, 1)).Sub(dimT.Scale(big.NewRat(2, 1)))
	diff := energy.Diff(keplerBug)
	if len(diff) != 1 || diff["M"] != "+1" {
		t.Fatalf("kepler diff = %v, want map[M:+1]", diff)
	}
	negDiff := keplerBug.Diff(energy)
	if len(negDiff) != 1 || negDiff["M"] != "-1" {
		t.Fatalf("reverse kepler diff = %v, want map[M:-1]", negDiff)
	}

	// Fractional exponents: sqrt(L * T^-2) = L^(1/2) T^-1
	accel := dimL.Sub(dimT.Scale(big.NewRat(2, 1)))
	sqrtAccel := accel.Scale(big.NewRat(1, 2))
	if got := sqrtAccel.String(); got != "L^1/2 T^-1" {
		t.Fatalf("sqrt(accel) = %q, want %q", got, "L^1/2 T^-1")
	}
	if !sqrtAccel.Add(sqrtAccel).Equal(accel) {
		t.Fatalf("sqrt(a)*sqrt(a) != a")
	}

	// Neg & cancellation -> dimensionless
	if !energy.Add(energy.Neg()).IsDimensionless() {
		t.Fatal("E + (-E) should be dimensionless")
	}
	if got := Dimensionless().String(); got != "1" {
		t.Fatalf("Dimensionless().String() = %q, want %q", got, "1")
	}

	// Canonical merges duplicate custom dims and drops zeros.
	raw := Vec{
		SI: [NumSI]*big.Rat{L: big.NewRat(0, 1), M: big.NewRat(2, 4)},
		Custom: []CustomDim{
			{ID: 5, Exp: big.NewRat(1, 3)},
			{ID: 2, Exp: big.NewRat(1, 1)},
			{ID: 5, Exp: big.NewRat(-1, 3)},
			{ID: 2, Exp: big.NewRat(1, 2)},
		},
	}
	c := raw.Canonical()
	if c.SI[L] != nil {
		t.Fatalf("expected zero SI[L] to be nil, got %v", c.SI[L])
	}
	if c.SI[M].RatString() != "1/2" {
		t.Fatalf("expected reduced SI[M] = 1/2, got %s", c.SI[M].RatString())
	}
	if len(c.Custom) != 1 || c.Custom[0].ID != 2 || c.Custom[0].Exp.RatString() != "3/2" {
		t.Fatalf("unexpected canonical custom dims: %+v", c.Custom)
	}
	if !raw.Equal(c) {
		t.Fatal("raw should equal its canonical form")
	}
	// Immutability check: mutating source rat does not mutate canonical copy.
	raw.SI[M].SetInt64(99)
	if c.SI[M].RatString() != "1/2" {
		t.Fatal("Canonical did not clone *big.Rat")
	}
}

func TestRegistryUnitsAndConversions(t *testing.T) {
	reg := NewRegistry()

	// All 7 SI base dims & units present.
	for _, d := range []string{"L", "M", "T", "I", "Theta", "N", "J"} {
		if _, ok := reg.LookupDim(d); !ok {
			t.Fatalf("missing SI base dim %q", d)
		}
	}
	for _, u := range []string{"m", "kg", "s", "A", "K", "mol", "cd", "N", "J", "W", "Pa", "Hz", "C", "V", "km", "cm", "mm", "g", "mg", "ms", "us", "ns", "min", "hr", "inch", "eV", "rad", "deg"} {
		if _, ok := reg.LookupUnit(u); !ok {
			t.Fatalf("missing preloaded unit %q", u)
		}
	}

	km, _ := reg.LookupUnit("km")
	m, _ := reg.LookupUnit("m")
	ratio, tag, err := reg.ConvertFactor(km, m)
	if err != nil || tag != ConstNone || ratio.RatString() != "1000" {
		t.Fatalf("km->m = (%v, %q, %v), want (1000, \"\", nil)", ratio, tag, err)
	}

	inch, _ := reg.LookupUnit("inch")
	cm, _ := reg.LookupUnit("cm")
	ratio, tag, err = reg.ConvertFactor(inch, cm)
	if err != nil || tag != ConstNone || ratio.RatString() != "127/50" {
		t.Fatalf("inch->cm = (%v, %q, %v), want (127/50, \"\", nil)", ratio, tag, err)
	}

	hr, _ := reg.LookupUnit("hr")
	ms, _ := reg.LookupUnit("ms")
	ratio, tag, err = reg.ConvertFactor(hr, ms)
	if err != nil || tag != ConstNone || ratio.RatString() != "3600000" {
		t.Fatalf("hr->ms = (%v, %q, %v), want (3600000, \"\", nil)", ratio, tag, err)
	}

	// Irrational factor conversion: deg <-> rad.
	deg, _ := reg.LookupUnit("deg")
	rad, _ := reg.LookupUnit("rad")
	ratio, tag, err = reg.ConvertFactor(deg, rad)
	if err != nil || tag != ConstPi || ratio.RatString() != "1/180" {
		t.Fatalf("deg->rad = (%v, %q, %v), want (1/180, pi, nil)", ratio, tag, err)
	}
	ratio, tag, err = reg.ConvertFactor(rad, deg)
	if err != nil || tag != ConstInvPi || ratio.RatString() != "180" {
		t.Fatalf("rad->deg = (%v, %q, %v), want (180, 1/pi, nil)", ratio, tag, err)
	}

	// Mismatched dimensions fail.
	s, _ := reg.LookupUnit("s")
	if _, _, err := reg.ConvertFactor(m, s); err == nil {
		t.Fatal("expected error converting m to s")
	}

	// Exact eV to J.
	ev, _ := reg.LookupUnit("eV")
	joule, _ := reg.LookupUnit("J")
	ratio, tag, err = reg.ConvertFactor(ev, joule)
	if err != nil || tag != ConstNone {
		t.Fatalf("eV->J failed: %v, tag=%q", err, tag)
	}
	wantEV := new(big.Rat).SetFrac(big.NewInt(1602176634), new(big.Int).Exp(big.NewInt(10), big.NewInt(28), nil))
	if ratio.Cmp(wantEV) != 0 {
		t.Fatalf("eV->J = %s, want %s", ratio.RatString(), wantEV.RatString())
	}

	// Compound unit expression parsing including division after exponents.
	uJ, err := reg.EvalUnitExpr("kg*m^2/s^2")
	if err != nil {
		t.Fatalf("EvalUnitExpr(kg*m^2/s^2) error: %v", err)
	}
	if !uJ.Dim.Equal(joule.Dim) || uJ.Scale.RatString() != "1" {
		t.Fatalf("kg*m^2/s^2 = (%s, %s), want (%s, 1)", uJ.Dim, uJ.Scale.RatString(), joule.Dim)
	}

	// Unit conversion with compound expressions: km/hr -> m/s.
	kmhr, err := reg.EvalUnitExpr("km/hr")
	if err != nil {
		t.Fatalf("EvalUnitExpr(km/hr) error: %v", err)
	}
	mps, err := reg.EvalUnitExpr("m/s")
	if err != nil {
		t.Fatalf("EvalUnitExpr(m/s) error: %v", err)
	}
	ratio, tag, err = reg.ConvertFactor(kmhr, mps)
	if err != nil || tag != ConstNone || ratio.RatString() != "5/18" {
		t.Fatalf("km/hr -> m/s = (%v, %q, %v), want (5/18, \"\", nil)", ratio, tag, err)
	}

	// Fractional unit exponent on scale=1 succeeds; on irrational scale fails honestly.
	sqrtM, err := reg.EvalUnitExpr("m^(1/2)")
	if err != nil || sqrtM.Dim.String() != "L^1/2" || sqrtM.Scale.RatString() != "1" {
		t.Fatalf("m^(1/2) = (%+v, %v)", sqrtM, err)
	}
	if _, err := reg.EvalUnitExpr("km^(1/2)"); err == nil {
		t.Fatal("expected error for irrational scale km^(1/2)")
	}
	// Exact square root scale succeeds: (100*m)^(1/2) -> scale 10.
	u10, err := reg.EvalUnitExpr("(100*m)^(1/2)")
	if err != nil || u10.Scale.RatString() != "10" || u10.Dim.String() != "L^1/2" {
		t.Fatalf("(100*m)^(1/2) = (%+v, %v), want scale=10 dim=L^1/2", u10, err)
	}

	// Custom base dimension & user unit.
	cur, err := reg.DefineCustomBase("Currency")
	if err != nil {
		t.Fatalf("DefineCustomBase failed: %v", err)
	}
	if err := reg.DefineUnit("USD", Unit{Dim: cur, Scale: big.NewRat(1, 1)}); err != nil {
		t.Fatalf("DefineUnit(USD) failed: %v", err)
	}
	usdPerHr, err := reg.EvalUnitExpr("USD/hr")
	if err != nil {
		t.Fatalf("EvalUnitExpr(USD/hr) failed: %v", err)
	}
	if got := usdPerHr.Dim.StringWithNames(reg.CustomNames()); got != "T^-1 Currency^1" {
		t.Fatalf("USD/hr dim = %q, want %q", got, "T^-1 Currency^1")
	}

	// DefineDim & EvalDimExpr.
	velDim, err := reg.EvalDimExpr("L/T")
	if err != nil {
		t.Fatalf("EvalDimExpr(L/T) failed: %v", err)
	}
	if err := reg.DefineDim("Velocity", velDim); err != nil {
		t.Fatalf("DefineDim failed: %v", err)
	}
	if got, ok := reg.LookupDim("Velocity"); !ok || got.String() != "L^1 T^-1" {
		t.Fatalf("LookupDim(Velocity) = (%s, %v)", got, ok)
	}

	// Unit expr with 1/s and pi/180.
	invS, err := reg.EvalUnitExpr("1/s")
	if err != nil || invS.Dim.String() != "T^-1" {
		t.Fatalf("EvalUnitExpr(1/s) = (%+v, %v)", invS, err)
	}
	piDiv180, err := reg.EvalUnitExpr("pi/180")
	if err != nil || piDiv180.Factor != ConstPi || piDiv180.Scale.RatString() != "1/180" {
		t.Fatalf("EvalUnitExpr(pi/180) = (%+v, %v)", piDiv180, err)
	}
}

func TestBuckinghamPiPendulumAndMultiGroup(t *testing.T) {
	dimL := BaseSI(L)
	dimM := BaseSI(M)
	dimT := BaseSI(T)
	dimG := dimL.Sub(dimT.Scale(big.NewRat(2, 1)))

	// Simple pendulum: T, g, l -> rank 2, 1 group: T^2 * g^1 * l^-1
	res, err := BuckinghamPi([]string{"T", "g", "l"}, []Vec{dimT, dimG, dimL})
	if err != nil {
		t.Fatalf("BuckinghamPi pendulum error: %v", err)
	}
	if res.Rank != 2 {
		t.Fatalf("pendulum rank = %d, want 2", res.Rank)
	}
	if len(res.Groups) != 1 {
		t.Fatalf("pendulum groups = %d, want 1", len(res.Groups))
	}
	if res.Formatted[0] != "T^2 * g^1 * l^-1" {
		t.Fatalf("pendulum formatted = %q, want %q", res.Formatted[0], "T^2 * g^1 * l^-1")
	}
	if res.Normalized[0] != "T^1 * g^1/2 * l^-1/2" {
		t.Fatalf("pendulum normalized = %q, want %q", res.Normalized[0], "T^1 * g^1/2 * l^-1/2")
	}
	want := []string{"2", "1", "-1"}
	for i, w := range want {
		if res.Groups[0][i].RatString() != w {
			t.Fatalf("group[0][%d] = %s, want %s", i, res.Groups[0][i].RatString(), w)
		}
	}

	// Reynolds number: rho, v, D, mu -> rank 3, 1 group: rho^1 * v^1 * D^1 * mu^-1
	dimRho := dimM.Sub(dimL.Scale(big.NewRat(3, 1)))
	dimV := dimL.Sub(dimT)
	dimMu := dimM.Sub(dimL).Sub(dimT)
	re, err := BuckinghamPi([]string{"rho", "v", "D", "mu"}, []Vec{dimRho, dimV, dimL, dimMu})
	if err != nil {
		t.Fatalf("BuckinghamPi Reynolds error: %v", err)
	}
	if re.Rank != 3 || len(re.Groups) != 1 {
		t.Fatalf("Reynolds rank=%d groups=%d, want 3, 1", re.Rank, len(re.Groups))
	}
	if re.Formatted[0] != "rho^1 * v^1 * D^1 * mu^-1" {
		t.Fatalf("Reynolds formatted = %q, want %q", re.Formatted[0], "rho^1 * v^1 * D^1 * mu^-1")
	}

	// Multi-group with fractional exponent input & custom dim.
	dimC := CustomBase(1)
	res2, err := BuckinghamPi(
		[]string{"x", "y", "a", "b"},
		[]Vec{dimL, dimL.Scale(big.NewRat(1, 2)), dimC, dimC.Scale(big.NewRat(2, 1))},
	)
	if err != nil {
		t.Fatalf("BuckinghamPi multi-group error: %v", err)
	}
	if res2.Rank != 2 || len(res2.Groups) != 2 {
		t.Fatalf("multi-group rank=%d groups=%d, want 2, 2", res2.Rank, len(res2.Groups))
	}
	if res2.Formatted[0] != "x^1 * y^-2" || res2.Formatted[1] != "a^2 * b^-1" {
		t.Fatalf("unexpected multi-group formatted: %v", res2.Formatted)
	}

	// Dimensionless inputs produce standard basis.
	resDL, err := BuckinghamPi([]string{"u", "v"}, []Vec{Dimensionless(), Dimensionless()})
	if err != nil {
		t.Fatalf("BuckinghamPi dimensionless error: %v", err)
	}
	if resDL.Rank != 0 || len(resDL.Groups) != 2 {
		t.Fatalf("dimensionless rank=%d groups=%d, want 0, 2", resDL.Rank, len(resDL.Groups))
	}

	// Error cases.
	if _, err := BuckinghamPi([]string{"a"}, []Vec{}); err == nil {
		t.Fatal("expected error for mismatched lengths")
	}
	if _, err := BuckinghamPi(nil, nil); err == nil {
		t.Fatal("expected error for empty input")
	}
	if _, err := BuckinghamPi([]string{"x", "x"}, []Vec{BaseSI(L), BaseSI(L)}); err == nil {
		t.Fatal("expected error for duplicate variable names")
	}
}

func TestRegistryTypesDimEnvAlignment(t *testing.T) {
	reg := NewRegistry()
	cases := []struct {
		unit      string
		wantScale *big.Rat
		baseUnit  string
	}{
		{"1", big.NewRat(1, 1), "1"},
		{"um", big.NewRat(1, 1_000_000), "m"},
		{"nm", big.NewRat(1, 1_000_000_000), "m"},
		{"ft", big.NewRat(3048, 10000), "m"},
		{"h", big.NewRat(3600, 1), "s"},
		{"mA", big.NewRat(1, 1000), "A"},
		{"kN", big.NewRat(1000, 1), "N"},
		{"kJ", big.NewRat(1000, 1), "J"},
		{"kW", big.NewRat(1000, 1), "W"},
		{"kPa", big.NewRat(1000, 1), "Pa"},
		{"kHz", big.NewRat(1000, 1), "Hz"},
		{"MHz", big.NewRat(1_000_000, 1), "Hz"},
		{"Ohm", big.NewRat(1, 1), "V/A"},
		{"F", big.NewRat(1, 1), "C/V"},
	}
	for _, tc := range cases {
		u, ok := reg.LookupUnit(tc.unit)
		if !ok {
			t.Fatalf("missing unit %q in dim.NewRegistry()", tc.unit)
		}
		base, err := reg.EvalUnitExpr(tc.baseUnit)
		if err != nil {
			t.Fatalf("EvalUnitExpr(%q) failed: %v", tc.baseUnit, err)
		}
		ratio, tag, err := reg.ConvertFactor(u, base)
		if err != nil {
			t.Fatalf("ConvertFactor(%s -> %s) failed: %v", tc.unit, tc.baseUnit, err)
		}
		if tag != ConstNone || ratio.Cmp(tc.wantScale) != 0 {
			t.Fatalf("unit %s -> %s: got ratio=%s tag=%s, want %s none", tc.unit, tc.baseUnit, ratio.RatString(), tag, tc.wantScale.RatString())
		}
	}
}
