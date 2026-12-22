package pkgcert

import (
	"path/filepath"
	"testing"

	"noether/internal/diag"
	"noether/internal/kernel"
)

func TestBuildVerifyAndTamperRejection(t *testing.T) {
	src := []byte("println(\"Hello, World!\")\n")
	sp := diag.Span{File: "hello.noe", Line: 1, Col: 1}
	ob, err := kernel.NewObligation("o1", sp, kernel.StatusProved, kernel.RuleRefl, "1 == 1", kernel.ReflEvidence{Expr: "1"})
	if err != nil {
		t.Fatal(err)
	}
	cert := kernel.FinalizeCert(sha256Hex(src), []kernel.Obligation{ob})
	pkg, err := Build("hello", src, []byte("compiled-go"), cert)
	if err != nil {
		t.Fatalf("Build: %v", err)
	}

	out := filepath.Join(t.TempDir(), "hello.noe.pkg.json")
	if err := WriteJSON(out, pkg); err != nil {
		t.Fatal(err)
	}
	loaded, err := ReadJSON(out)
	if err != nil {
		t.Fatal(err)
	}
	if err := Verify(loaded); err != nil {
		t.Fatalf("Verify valid package failed: %v", err)
	}

	// Tampering with source MUST be rejected offline.
	loaded.Source = "println(\"Hacked!\")\n"
	if err := Verify(loaded); err == nil {
		t.Fatal("expected Verify to reject tampered source")
	}
}
