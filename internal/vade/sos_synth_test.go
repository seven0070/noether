package vade

import (
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/kernel"
)

func TestSOSSynthUnivariateQuarticAuto(t *testing.T) {
	dir := t.TempDir()
	// (x - 1)^4 + 1 = x^4 - 4x^3 + 6x^2 - 4x + 2, exact global min = 1 at x = 1.
	out, err := RunAlgebraTask(AlgebraTask{
		Name:       "quartic_auto",
		Kind:       "sos_synth",
		Poly:       "x^4 - 4*x^3 + 6*x^2 - 4*x + 2",
		LowerBound: "auto",
	}, dir)
	if err != nil {
		t.Fatalf("RunAlgebraTask: %v", err)
	}
	if out.EpistemicStatus != "PROVED" || !out.VerifiedByTCB {
		t.Fatalf("expected PROVED+TCB, got %+v", out)
	}
	if !strings.Contains(out.Goal, ">= 1") {
		t.Fatalf("expected synthesized lower bound >= 1, got goal %q", out.Goal)
	}
	cert, err := kernel.ReadJSON(out.CertPath)
	if err != nil {
		t.Fatalf("ReadJSON: %v", err)
	}
	if err := kernel.Verify(cert); err != nil {
		t.Fatalf("kernel.Verify rejected synthesized cert: %v", err)
	}
}

func TestSOSSynthUnivariateQuarticFixed(t *testing.T) {
	dir := t.TempDir()
	out, err := RunAlgebraTask(AlgebraTask{
		Name:       "quartic_fixed",
		Kind:       "sos_synth",
		Poly:       "x^4 + 2*x^2 + 5",
		LowerBound: "5",
	}, dir)
	if err != nil {
		t.Fatalf("RunAlgebraTask: %v", err)
	}
	if out.EpistemicStatus != "PROVED" || !out.VerifiedByTCB {
		t.Fatalf("expected PROVED+TCB, got %+v", out)
	}
	cert, err := kernel.ReadJSON(out.CertPath)
	if err != nil {
		t.Fatalf("ReadJSON: %v", err)
	}
	if err := kernel.Verify(cert); err != nil {
		t.Fatalf("kernel.Verify rejected synthesized cert: %v", err)
	}
}

func TestSOSSynthBivariateQuartic(t *testing.T) {
	dir := t.TempDir()
	// (x^2 - y^2)^2 + x^2 + y^2 = x^4 + y^4 - 2*x^2*y^2 + x^2 + y^2 >= 0
	out, err := RunAlgebraTask(AlgebraTask{
		Name:       "bivariate_quartic",
		Kind:       "sos_synth",
		Poly:       "x^4 + y^4 - 2*x^2*y^2 + x^2 + y^2",
		LowerBound: "0",
	}, dir)
	if err != nil {
		t.Fatalf("RunAlgebraTask: %v", err)
	}
	if out.EpistemicStatus != "PROVED" || !out.VerifiedByTCB {
		t.Fatalf("expected PROVED+TCB, got %+v", out)
	}
	cert, err := kernel.ReadJSON(out.CertPath)
	if err != nil {
		t.Fatalf("ReadJSON: %v", err)
	}
	if err := kernel.Verify(cert); err != nil {
		t.Fatalf("kernel.Verify rejected synthesized cert: %v", err)
	}
	if filepath.Ext(out.CertPath) != ".json" {
		t.Fatalf("expected .cert.json path, got %q", out.CertPath)
	}
}

func TestSOSSynthRefutedFalseInequality(t *testing.T) {
	dir := t.TempDir()
	// x^2 - 4*x + 1 = -3 at x = 2 < 0
	out, err := RunAlgebraTask(AlgebraTask{
		Name:       "false_quad",
		Kind:       "sos_synth",
		Poly:       "x^2 - 4*x + 1",
		LowerBound: "0",
	}, dir)
	if err != nil {
		t.Fatalf("RunAlgebraTask: %v", err)
	}
	if out.EpistemicStatus != "REFUTED" || !out.VerifiedByTCB {
		t.Fatalf("expected REFUTED+TCB, got %+v", out)
	}
	if !strings.Contains(out.Detail, "counterexample") {
		t.Fatalf("expected counterexample detail, got %q", out.Detail)
	}
}

func TestSOSSynthHomogeneousQuarticAMGM4Var(t *testing.T) {
	dir := t.TempDir()
	// 4-var quartic AM-GM: a^4 + b^4 + c^4 + d^4 - 4*a*b*c*d >= 0
	// Notice a^2*b^2 has coeff 0, so exact degree-2 homogeneous Newton-polytope basis
	// + symmetry-orbit SDP is required.
	out, err := RunAlgebraTask(AlgebraTask{
		Name:       "quartic_amgm_4var",
		Kind:       "sos_synth",
		Poly:       "a^4 + b^4 + c^4 + d^4 - 4*a*b*c*d",
		LowerBound: "0",
	}, dir)
	if err != nil {
		t.Fatalf("RunAlgebraTask: %v", err)
	}
	if out.EpistemicStatus != "PROVED" || !out.VerifiedByTCB {
		t.Fatalf("expected PROVED+TCB, got %+v", out)
	}
	cert, err := kernel.ReadJSON(out.CertPath)
	if err != nil {
		t.Fatalf("ReadJSON: %v", err)
	}
	if err := kernel.Verify(cert); err != nil {
		t.Fatalf("kernel.Verify rejected 4-var AM-GM cert: %v", err)
	}
}

func TestSOSSynthCirtoajeCyclicQuartic(t *testing.T) {
	dir := t.TempDir()
	// Cirtoaje's inequality: (a^2 + b^2 + c^2)^2 - 3*(a^3*b + b^3*c + c^3*a) >= 0
	// Unique rank-2 PSD Gram point on the boundary of the C_3-invariant Gram cone.
	out, err := RunAlgebraTask(AlgebraTask{
		Name:       "cirtoaje_cyclic_quartic",
		Kind:       "sos_synth",
		Poly:       "(a^2 + b^2 + c^2)^2 - 3*(a^3*b + b^3*c + c^3*a)",
		LowerBound: "0",
	}, dir)
	if err != nil {
		t.Fatalf("RunAlgebraTask: %v", err)
	}
	if out.EpistemicStatus != "PROVED" || !out.VerifiedByTCB {
		t.Fatalf("expected PROVED+TCB, got %+v", out)
	}
	cert, err := kernel.ReadJSON(out.CertPath)
	if err != nil {
		t.Fatalf("ReadJSON: %v", err)
	}
	if err := kernel.Verify(cert); err != nil {
		t.Fatalf("kernel.Verify rejected Cirtoaje cert: %v", err)
	}
}

func TestSOSSynthUnseenHomogeneousAndRejections(t *testing.T) {
	provedCases := []struct {
		name string
		poly string
	}{
		{"unseen_cyclic_quartic_slack", "(a^2 + b^2 + c^2)^2 - 2*(a^3*b + b^3*c + c^3*a)"},
		{"unseen_sym_3var_quartic", "2*(a^4 + b^4 + c^4) + 3*(a^2*b^2 + b^2*c^2 + c^2*a^2) - 5*a*b*c*(a + b + c)"},
		{"unseen_4var_amgm_slack", "a^4 + b^4 + c^4 + d^4 - 2*a*b*c*d"},
	}
	for _, tc := range provedCases {
		t.Run(tc.name, func(t *testing.T) {
			out, err := RunAlgebraTask(AlgebraTask{
				Name:       tc.name,
				Kind:       "sos_synth",
				Poly:       tc.poly,
				LowerBound: "0",
			}, t.TempDir())
			if err != nil {
				t.Fatalf("RunAlgebraTask: %v", err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByTCB {
				t.Fatalf("expected PROVED+TCB for %s, got %+v", tc.name, out)
			}
			cert, err := kernel.ReadJSON(out.CertPath)
			if err != nil {
				t.Fatalf("ReadJSON: %v", err)
			}
			if err := kernel.Verify(cert); err != nil {
				t.Fatalf("kernel.Verify rejected %s cert: %v", tc.name, err)
			}
		})
	}

	falseCases := []struct {
		name string
		poly string
	}{
		{"false_quartic_overclaim", "a^4 + b^4 - a^3*b - a*b^3 - (a - b)^4"},
		{"false_cirtoaje_coeff4", "(a^2 + b^2 + c^2)^2 - 4*(a^3*b + b^3*c + c^3*a)"},
		{"false_4var_amgm_coeff5", "a^4 + b^4 + c^4 + d^4 - 5*a*b*c*d"},
	}
	for _, tc := range falseCases {
		t.Run(tc.name, func(t *testing.T) {
			out, err := RunAlgebraTask(AlgebraTask{
				Name:       tc.name,
				Kind:       "sos_synth",
				Poly:       tc.poly,
				LowerBound: "0",
			}, t.TempDir())
			if err != nil {
				t.Fatalf("RunAlgebraTask: %v", err)
			}
			if out.EpistemicStatus != "REFUTED" || !out.VerifiedByTCB {
				t.Fatalf("expected REFUTED+TCB for %s, got %+v", tc.name, out)
			}
		})
	}
}

func TestSOSSynthMultiplierAndBarrierNewton(t *testing.T) {
	// 1. Asymmetric coupled quartic (zero symmetry, tight interior) solved by Phase-I log-barrier Newton SDP.
	t.Run("asymmetric_coupled_quartic_barrier_sdp", func(t *testing.T) {
		out, err := RunAlgebraTask(AlgebraTask{
			Name:       "asymmetric_coupled_quartic_sos",
			Kind:       "sos_synth",
			Poly:       "a^4 + b^4 + c^4 + 2*a^2*b^2 + 2*a^2*c^2 + 4*b^2*c^2 - 2*a^3*b - 8*a*b^2*c + 2*a*b*c^2",
			LowerBound: "0",
		}, t.TempDir())
		if err != nil {
			t.Fatalf("RunAlgebraTask: %v", err)
		}
		if out.EpistemicStatus != "PROVED" || !out.VerifiedByTCB {
			t.Fatalf("expected PROVED+TCB, got %+v", out)
		}
		cert, err := kernel.ReadJSON(out.CertPath)
		if err != nil {
			t.Fatalf("ReadJSON: %v", err)
		}
		if err := kernel.Verify(cert); err != nil {
			t.Fatalf("kernel.Verify rejected asymmetric coupled quartic cert: %v", err)
		}
	})

	// 2. Non-SOS nonnegative forms (Motzkin deg-6 homogeneous & inhomogeneous) via Artin/Reznick multiplier-SOS.
	multCases := []struct {
		name string
		poly string
		vars []string
	}{
		{
			name: "motzkin_inhomog_deg6",
			poly: "u^4*v^2 + u^2*v^4 + 1 - 3*u^2*v^2",
			vars: []string{"u", "v"},
		},
		{
			name: "motzkin_homog_ternary_deg6",
			poly: "x^4*y^2 + x^2*y^4 + z^6 - 3*x^2*y^2*z^2",
			vars: []string{"x", "y", "z"},
		},
	}
	for _, tc := range multCases {
		t.Run(tc.name, func(t *testing.T) {
			p, err := parseRatPoly(tc.poly, tc.vars)
			if err != nil {
				t.Fatalf("parseRatPoly: %v", err)
			}
			mult, _, _, terms, ok := synthesizeMultiplierSOS(p)
			if !ok || mult == nil || len(terms) == 0 {
				t.Fatalf("expected synthesizeMultiplierSOS to certify %s", tc.name)
			}
			if !verifySOSTermsExact(mult.mul(p), terms) {
				t.Fatalf("multiplier SOS terms failed exact identity check for %s", tc.name)
			}
		})
	}

	// 3. False non-SOS form must be rejected by synthesizeMultiplierSOS.
	t.Run("false_motzkin_coeff4_rejected", func(t *testing.T) {
		p, err := parseRatPoly("x^4*y^2 + x^2*y^4 + z^6 - 4*x^2*y^2*z^2", []string{"x", "y", "z"})
		if err != nil {
			t.Fatalf("parseRatPoly: %v", err)
		}
		if _, _, _, _, ok := synthesizeMultiplierSOS(p); ok {
			t.Fatalf("synthesizeMultiplierSOS MUST reject false Motzkin coeff-4 form")
		}
	})
}

func TestSOSSignedFourTermAMGM(t *testing.T) {
	cases := []struct {
		name string
		poly string
		vars []string
		want bool
	}{
		{"quaternary_quartic_minus", "w^4 + x^2*y^2 + y^2*z^2 + z^2*x^2 - 4*w*x*y*z", []string{"w", "x", "y", "z"}, true},
		{"quaternary_quartic_plus", "w^4 + x^2*y^2 + y^2*z^2 + z^2*x^2 + 4*w*x*y*z", []string{"w", "x", "y", "z"}, true},
		{"scaled_quaternary_quartic", "2*a^4 + 2*b^2*c^2 + 2*c^2*d^2 + 2*d^2*b^2 - 8*a*b*c*d", []string{"a", "b", "c", "d"}, true},
		{"permuted_vars_quartic", "b^2*c^2 + a^4 + c^2*d^2 + d^2*b^2 - 4*a*b*c*d", []string{"a", "b", "c", "d"}, true},
		{"reject_coeff_5", "w^4 + x^2*y^2 + y^2*z^2 + z^2*x^2 - 5*w*x*y*z", []string{"w", "x", "y", "z"}, false},
		{"reject_unmatched_cross", "w^4 + x^2*y^2 + y^2*z^2 + z^2*x^2 - 4*w^2*x*y", []string{"w", "x", "y", "z"}, false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			p, err := parseRatPoly(tc.poly, tc.vars)
			if err != nil {
				t.Fatalf("parseRatPoly: %v", err)
			}
			_, ok := matchSignedFourTermAMGM(p)
			if ok != tc.want {
				t.Fatalf("matchSignedFourTermAMGM(%s) = %v, want %v", tc.poly, ok, tc.want)
			}
		})
	}
}
