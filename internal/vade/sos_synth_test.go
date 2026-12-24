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
