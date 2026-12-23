package registry

import (
	"crypto/ed25519"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"testing"

	"noether/internal/diag"
	"noether/internal/kernel"
	"noether/internal/pkgcert"
)

var verifierBin string // freshly built cmd/noether-verify (the minimal-TCB standalone checker)

func TestMain(m *testing.M) {
	code := func() int {
		root, err := filepath.Abs("../..")
		if err != nil {
			panic(err)
		}
		dir, err := os.MkdirTemp("", "noether-registry-test-*")
		if err != nil {
			panic(err)
		}
		defer os.RemoveAll(dir)
		verifierBin = filepath.Join(dir, "noether-verify")
		cmd := exec.Command("go", "build", "-o", verifierBin, "./cmd/noether-verify")
		cmd.Dir = root
		cmd.Env = append(os.Environ(), "CGO_ENABLED=0", "GOTOOLCHAIN=local")
		if out, err := cmd.CombinedOutput(); err != nil {
			panic("building noether-verify failed: " + err.Error() + "\n" + string(out))
		}
		return m.Run()
	}()
	os.Exit(code)
}

// mkPkg builds a genuine, kernel-verified proof-carrying package with the requested overall status.
func mkPkg(t testing.TB, name, source string, status kernel.Status) *pkgcert.Package {
	t.Helper()
	sp := diag.Span{File: name + ".noe", Line: 1, Col: 1}
	var ob kernel.Obligation
	var err error
	switch status {
	case kernel.StatusProved:
		ob, err = kernel.NewObligation("o1", sp, kernel.StatusProved, kernel.RuleRefl, "1 == 1", kernel.ReflEvidence{Expr: "1"})
	case kernel.StatusRefuted:
		ob, err = kernel.NewObligation("o1", sp, kernel.StatusRefuted, kernel.RuleRuntimeCheck, "x > 0", kernel.RuntimeCheckEvidence{Contract: "x > 0", Passed: false})
	case kernel.StatusUnknown:
		ob, err = kernel.NewObligation("o1", sp, kernel.StatusUnknown, kernel.RulePrimeCert, "is_prime(huge)", kernel.PrimeCertEvidence{
			N: "170141183460469231731687303715884105727", Kind: "bpsw", Status: "PROBABILISTIC_PRIME"})
	default:
		t.Fatalf("mkPkg: unsupported status %s", status)
	}
	if err != nil {
		t.Fatal(err)
	}
	cert := kernel.FinalizeCert(sha([]byte(source)), []kernel.Obligation{ob})
	pkg, err := pkgcert.Build(name, []byte(source), []byte("artifact-"+name), cert)
	if err != nil {
		t.Fatalf("pkgcert.Build(%s): %v", status, err)
	}
	if pkg.OverallStatus != status {
		t.Fatalf("built package status %s, want %s", pkg.OverallStatus, status)
	}
	return pkg
}

func open(t *testing.T, opts ...Option) *Registry {
	t.Helper()
	r, err := Open(filepath.Join(t.TempDir(), "reg"), append([]Option{WithVerifier(verifierBin), RequireExternalVerifier()}, opts...)...)
	if err != nil {
		t.Fatal(err)
	}
	return r
}

func keys(t testing.TB) (ed25519.PublicKey, ed25519.PrivateKey) {
	t.Helper()
	pub, priv, err := GenerateKeypair()
	if err != nil {
		t.Fatal(err)
	}
	return pub, priv
}

func exists(p string) bool { _, err := os.Stat(p); return err == nil }

func TestGenerateKeypairIsEd25519(t *testing.T) {
	pub, priv := keys(t)
	if len(pub) != ed25519.PublicKeySize || len(priv) != ed25519.PrivateKeySize {
		t.Fatalf("sizes pub=%d priv=%d", len(pub), len(priv))
	}
	msg := []byte("noether")
	if !ed25519.Verify(pub, msg, ed25519.Sign(priv, msg)) {
		t.Fatal("stdlib ed25519 sign/verify round trip failed")
	}
	pub2, _ := keys(t)
	if KeyID(pub) == KeyID(pub2) || len(KeyID(pub)) != 16 {
		t.Fatal("key ids must be distinct 16-hex-char values")
	}
}

func TestPublishListInstallContentAddressed(t *testing.T) {
	r := open(t)
	pub, priv := keys(t)
	pkg := mkPkg(t, "hello", "println(\"Hello, World!\")\n", kernel.StatusProved)

	e, err := r.Publish(pkg, priv)
	if err != nil {
		t.Fatalf("Publish: %v", err)
	}
	if e.Name != "hello" || e.Version != "1.0.1" || e.Status != kernel.StatusProved || e.KeyID != KeyID(pub) {
		t.Fatalf("unexpected entry %+v", e)
	}
	// Content addressing: file name == SHA-256 of the file bytes.
	blobFile := filepath.Join(r.Dir(), "blobs", e.Digest+".pkg.json")
	raw, err := os.ReadFile(blobFile)
	if err != nil {
		t.Fatalf("blob not stored at its digest path: %v", err)
	}
	if sha(raw) != e.Digest {
		t.Fatal("blob file name is not the SHA-256 of its content")
	}
	if !exists(filepath.Join(r.Dir(), "index.json")) {
		t.Fatal("index.json missing")
	}

	list, err := r.List()
	if err != nil || len(list) != 1 || list[0] != e {
		t.Fatalf("List = %+v, %v", list, err)
	}

	got, err := r.Install("hello", "1.0.1", pub)
	if err != nil {
		t.Fatalf("Install: %v", err)
	}
	if got.Source != pkg.Source || got.Name != "hello" || got.OverallStatus != kernel.StatusProved || pkgcert.Verify(got) != nil {
		t.Fatalf("installed package differs: %+v", got)
	}
	if latest, err := r.Install("hello", "", pub); err != nil || latest.SourceSHA256 != pkg.SourceSHA256 {
		t.Fatalf("Install latest: %v", err)
	}

	// Idempotent republish; second package of the same name gets the next version; latest follows.
	if again, err := r.Publish(pkg, priv); err != nil || again.Version != "1.0.2" {
		t.Fatalf("second Publish of identical content under auto-version: %+v %v", again, err)
	}
	v2 := mkPkg(t, "hello", "println(\"v3\")\n", kernel.StatusProved)
	e3, err := r.Publish(v2, priv)
	if err != nil || e3.Version != "1.0.3" {
		t.Fatalf("Publish v3: %+v %v", e3, err)
	}
	latest, err := r.Install("hello", "latest", pub)
	if err != nil || latest.Source != v2.Source {
		t.Fatalf("latest should be 1.0.3: %v", err)
	}
	rep, err := r.VerifyAll(pub)
	if err != nil || len(rep.Entries) != 3 || len(rep.Orphans) != 0 {
		t.Fatalf("VerifyAll: %+v %v", rep, err)
	}
	for _, v := range rep.Entries {
		if !v.OK {
			t.Fatalf("entry not OK: %+v", v)
		}
	}

	// Explicit versions are immutable.
	if _, err := r.PublishVersion(pkg, "2.0.0", priv); err != nil {
		t.Fatal(err)
	}
	if _, err := r.PublishVersion(pkg, "2.0.0", priv); err != nil {
		t.Fatalf("identical republish must be idempotent: %v", err)
	}
	if _, err := r.PublishVersion(v2, "2.0.0", priv); !errors.Is(err, ErrConflict) {
		t.Fatalf("different content under same version must be ErrConflict, got %v", err)
	}
	if _, err := r.Install("hello", "9.9.9", pub); !errors.Is(err, ErrNotFound) {
		t.Fatalf("want ErrNotFound, got %v", err)
	}
	if _, err := r.Install("nope", "", pub); !errors.Is(err, ErrNotFound) {
		t.Fatalf("want ErrNotFound, got %v", err)
	}

	// A second registry handle on the same directory sees the same data (persistence).
	r2, err := Open(r.Dir(), WithVerifier(verifierBin))
	if err != nil {
		t.Fatal(err)
	}
	if l2, _ := r2.List(); len(l2) != 4 {
		t.Fatalf("reopened registry lists %d entries, want 4", len(l2))
	}
	dest := t.TempDir()
	path, err := r2.InstallTo("hello", "1.0.1", pub, dest)
	if err != nil {
		t.Fatal(err)
	}
	if loaded, err := pkgcert.ReadJSON(path); err != nil || pkgcert.Verify(loaded) != nil {
		t.Fatalf("InstallTo wrote an invalid package: %v", err)
	}
}

func TestListSortedByNameThenNumericVersion(t *testing.T) {
	r := open(t)
	_, priv := keys(t)
	pkg := mkPkg(t, "zeta", "println(1)\n", kernel.StatusProved)
	other := mkPkg(t, "alpha", "println(2)\n", kernel.StatusProved)
	for _, v := range []string{"1.10.0", "1.2.0", "1.9.0"} {
		if _, err := r.PublishVersion(pkg, v, priv); err != nil {
			t.Fatal(err)
		}
	}
	if _, err := r.Publish(other, priv); err != nil {
		t.Fatal(err)
	}
	l, _ := r.List()
	var got []string
	for _, e := range l {
		got = append(got, e.Name+"@"+e.Version)
	}
	want := "alpha@1.0.1 zeta@1.2.0 zeta@1.9.0 zeta@1.10.0"
	if strings.Join(got, " ") != want {
		t.Fatalf("order %v, want %s", got, want)
	}
}

func TestTamperedBlobRejectedByInstallAndVerifyAll(t *testing.T) {
	r := open(t)
	pub, priv := keys(t)
	pkg := mkPkg(t, "hello", "println(\"Hello, World!\")\n", kernel.StatusProved)
	e, err := r.Publish(pkg, priv)
	if err != nil {
		t.Fatal(err)
	}
	blobFile := filepath.Join(r.Dir(), "blobs", e.Digest+".pkg.json")
	orig, _ := os.ReadFile(blobFile)

	t.Run("flipped_source_byte", func(t *testing.T) {
		bad := strings.Replace(string(orig), "Hello, World!", "Hacked, World!", 1)
		if bad == string(orig) {
			t.Fatal("tamper did not change blob")
		}
		if err := os.WriteFile(blobFile, []byte(bad), 0o644); err != nil {
			t.Fatal(err)
		}
		if _, err := r.Install("hello", "1.0.1", pub); !errors.Is(err, ErrDigestMismatch) {
			t.Fatalf("Install must fail with ErrDigestMismatch, got %v", err)
		}
		rep, err := r.VerifyAll(pub)
		if err == nil || !errors.Is(err, ErrDigestMismatch) || rep.Entries[0].OK {
			t.Fatalf("VerifyAll must reject the tampered blob: %v %+v", err, rep)
		}
	})

	t.Run("truncated_blob", func(t *testing.T) {
		if err := os.WriteFile(blobFile, orig[:len(orig)/2], 0o644); err != nil {
			t.Fatal(err)
		}
		if _, err := r.Install("hello", "", pub); err == nil {
			t.Fatal("Install must reject a truncated blob")
		}
	})

	t.Run("deleted_blob", func(t *testing.T) {
		os.Remove(blobFile)
		if _, err := r.Install("hello", "", pub); err == nil {
			t.Fatal("Install must fail without the blob")
		}
		if _, err := r.VerifyAll(pub); err == nil {
			t.Fatal("VerifyAll must fail without the blob")
		}
	})

	t.Run("self_consistent_substitute_blob_with_edited_index", func(t *testing.T) {
		// Attacker publishes a different (individually valid) package, then points the signed entry at it.
		os.WriteFile(blobFile, orig, 0o644)
		evil := mkPkg(t, "hello", "println(\"evil\")\n", kernel.StatusProved)
		_, otherPriv := keys(t)
		r2 := open(t)
		ee, err := r2.Publish(evil, otherPriv)
		if err != nil {
			t.Fatal(err)
		}
		evilBlob, _ := os.ReadFile(filepath.Join(r2.Dir(), "blobs", ee.Digest+".pkg.json"))
		if err := os.WriteFile(filepath.Join(r.Dir(), "blobs", ee.Digest+".pkg.json"), evilBlob, 0o644); err != nil {
			t.Fatal(err)
		}
		ix, _ := os.ReadFile(filepath.Join(r.Dir(), "index.json"))
		edited := strings.Replace(string(ix), e.Digest, ee.Digest, 1)
		os.WriteFile(filepath.Join(r.Dir(), "index.json"), []byte(edited), 0o644)
		if _, err := r.Install("hello", "1.0.1", pub); !errors.Is(err, ErrBadSignature) {
			t.Fatalf("edited digest must break the Ed25519 signature, got %v", err)
		}
	})
}

func TestWrongOrMalformedPublicKeyRejected(t *testing.T) {
	r := open(t)
	pub, priv := keys(t)
	if _, err := r.Publish(mkPkg(t, "hello", "println(1)\n", kernel.StatusProved), priv); err != nil {
		t.Fatal(err)
	}
	wrong, _ := keys(t)
	if _, err := r.Install("hello", "1.0.1", wrong); !errors.Is(err, ErrBadSignature) {
		t.Fatalf("wrong pubkey must yield ErrBadSignature, got %v", err)
	}
	if _, err := r.VerifyAll(wrong); !errors.Is(err, ErrBadSignature) {
		t.Fatalf("VerifyAll with wrong pubkey must fail, got %v", err)
	}
	if _, err := r.Install("hello", "1.0.1", pub[:10]); !errors.Is(err, ErrBadKey) {
		t.Fatalf("short pubkey must yield ErrBadKey, got %v", err)
	}
	if _, err := r.Install("hello", "1.0.1", nil); !errors.Is(err, ErrBadKey) {
		t.Fatalf("nil pubkey must yield ErrBadKey, got %v", err)
	}
	if _, err := r.Publish(mkPkg(t, "x", "println(2)\n", kernel.StatusProved), priv[:5]); !errors.Is(err, ErrBadKey) {
		t.Fatalf("bad private key must yield ErrBadKey, got %v", err)
	}
	if _, err := r.Install("hello", "1.0.1", pub); err != nil {
		t.Fatalf("right key must still work: %v", err)
	}
}

func TestIndexEntryTamperBreaksSignature(t *testing.T) {
	r := open(t)
	pub, priv := keys(t)
	if _, err := r.Publish(mkPkg(t, "hello", "println(1)\n", kernel.StatusProved), priv); err != nil {
		t.Fatal(err)
	}
	ixPath := filepath.Join(r.Dir(), "index.json")
	ix, _ := os.ReadFile(ixPath)
	for name, edit := range map[string][2]string{
		"status":  {"\"status\": \"PROVED\"", "\"status\": \"CHECKED\""},
		"version": {"\"version\": \"1.0.1\"", "\"version\": \"9.0.0\""},
		"name":    {"\"name\": \"hello\"", "\"name\": \"hullo\""},
	} {
		bad := strings.Replace(string(ix), edit[0], edit[1], 1)
		if bad == string(ix) {
			t.Fatalf("%s edit did not apply", name)
		}
		os.WriteFile(ixPath, []byte(bad), 0o644)
		if _, err := r.VerifyAll(pub); !errors.Is(err, ErrBadSignature) {
			t.Errorf("%s tamper: want ErrBadSignature, got %v", name, err)
		}
	}
	os.WriteFile(ixPath, ix, 0o644)
	if _, err := r.VerifyAll(pub); err != nil {
		t.Fatalf("restored index must verify: %v", err)
	}
	// A corrupt index is an error, never silently treated as empty.
	os.WriteFile(ixPath, []byte("{not json"), 0o644)
	if _, err := r.List(); err == nil {
		t.Fatal("corrupt index must be an error")
	}
}

func TestPublishRejectsRefutedUnknownAndTamperedBeforeWriting(t *testing.T) {
	r := open(t)
	_, priv := keys(t)
	assertUntouched := func(t *testing.T) {
		t.Helper()
		if exists(filepath.Join(r.Dir(), "index.json")) {
			t.Fatal("index.json was written by a rejected Publish")
		}
		files, _ := os.ReadDir(filepath.Join(r.Dir(), "blobs"))
		if len(files) != 0 {
			t.Fatalf("blobs written by a rejected Publish: %v", files)
		}
	}

	t.Run("refuted", func(t *testing.T) {
		p := mkPkg(t, "bad", "println(1)\n", kernel.StatusRefuted) // genuinely valid REFUTED cert
		if err := pkgcert.Verify(p); err != nil {
			t.Fatalf("fixture must pass pkgcert.Verify: %v", err)
		}
		if _, err := r.Publish(p, priv); !errors.Is(err, ErrAdmission) || !strings.Contains(err.Error(), "REFUTED") {
			t.Fatalf("want ErrAdmission(REFUTED), got %v", err)
		}
		assertUntouched(t)
	})
	t.Run("unknown", func(t *testing.T) {
		p := mkPkg(t, "dunno", "println(1)\n", kernel.StatusUnknown)
		if _, err := r.Publish(p, priv); !errors.Is(err, ErrAdmission) || !strings.Contains(err.Error(), "UNKNOWN") {
			t.Fatalf("want ErrAdmission(UNKNOWN), got %v", err)
		}
		assertUntouched(t)
	})
	t.Run("tampered_source", func(t *testing.T) {
		p := mkPkg(t, "hello", "println(1)\n", kernel.StatusProved)
		p.Source = "println(\"Hacked\")\n"
		if _, err := r.Publish(p, priv); !errors.Is(err, ErrAdmission) {
			t.Fatalf("want ErrAdmission, got %v", err)
		}
		assertUntouched(t)
	})
	t.Run("tampered_status_label", func(t *testing.T) {
		p := mkPkg(t, "hello", "println(1)\n", kernel.StatusRefuted)
		p.OverallStatus = kernel.StatusProved // lie about the status
		if _, err := r.Publish(p, priv); !errors.Is(err, ErrAdmission) {
			t.Fatalf("want ErrAdmission, got %v", err)
		}
		assertUntouched(t)
	})
	t.Run("tampered_certificate", func(t *testing.T) {
		p := mkPkg(t, "hello", "println(1)\n", kernel.StatusProved)
		p.Cert.Obligations[0].Goal = "2 == 3"
		if _, err := r.Publish(p, priv); !errors.Is(err, ErrAdmission) {
			t.Fatalf("want ErrAdmission, got %v", err)
		}
		assertUntouched(t)
	})
	t.Run("nil_and_missing_cert", func(t *testing.T) {
		if _, err := r.Publish(nil, priv); !errors.Is(err, ErrAdmission) {
			t.Fatalf("nil: %v", err)
		}
		p := mkPkg(t, "hello", "println(1)\n", kernel.StatusProved)
		p.Cert = nil
		if _, err := r.Publish(p, priv); !errors.Is(err, ErrAdmission) {
			t.Fatalf("no cert: %v", err)
		}
		assertUntouched(t)
	})
	t.Run("bad_names", func(t *testing.T) {
		for _, n := range []string{"../evil", "a b", "", "x/y", ".hidden"} {
			p := mkPkg(t, "ok", "println(1)\n", kernel.StatusProved)
			p.Name = n
			if _, err := r.Publish(p, priv); err == nil {
				t.Errorf("name %q must be rejected", n)
			}
		}
		assertUntouched(t)
	})
}

func writeScript(t *testing.T, body string) string {
	t.Helper()
	p := filepath.Join(t.TempDir(), "fake-verify")
	if err := os.WriteFile(p, []byte("#!/bin/sh\n"+body+"\n"), 0o755); err != nil {
		t.Fatal(err)
	}
	return p
}

func TestExternalNoetherVerifyIsAMandatoryGate(t *testing.T) {
	_, priv := keys(t)
	pkg := mkPkg(t, "hello", "println(1)\n", kernel.StatusProved)

	// The real standalone verifier accepts a genuine package.
	r := open(t)
	if r.Verifier() != verifierBin {
		t.Fatalf("verifier = %q", r.Verifier())
	}
	if _, err := r.Publish(pkg, priv); err != nil {
		t.Fatalf("real noether-verify should admit: %v", err)
	}

	for name, script := range map[string]string{
		"exit_nonzero":         "echo '{\"valid\":false,\"error\":\"nope\"}'; exit 1",
		"garbage_output":       "echo hello; exit 0",
		"valid_but_wrong_stat": "echo '{\"valid\":true,\"status\":\"CHECKED\"}'; exit 0",
		"exit_zero_not_valid":  "echo '{\"valid\":false}'; exit 0",
	} {
		t.Run(name, func(t *testing.T) {
			rr, err := Open(filepath.Join(t.TempDir(), "reg"), WithVerifier(writeScript(t, script)))
			if err != nil {
				t.Fatal(err)
			}
			if _, err := rr.Publish(pkg, priv); !errors.Is(err, ErrAdmission) {
				t.Fatalf("want ErrAdmission, got %v", err)
			}
			if exists(filepath.Join(rr.Dir(), "index.json")) {
				t.Fatal("index written despite verifier rejection")
			}
		})
	}

	t.Run("install_gated_too", func(t *testing.T) {
		pub, priv := keys(t)
		reg := open(t)
		if _, err := reg.Publish(pkg, priv); err != nil {
			t.Fatal(err)
		}
		strict, err := Open(reg.Dir(), WithVerifier(writeScript(t, "exit 1")))
		if err != nil {
			t.Fatal(err)
		}
		if _, err := strict.Install("hello", "", pub); !errors.Is(err, ErrAdmission) {
			t.Fatalf("Install must be gated by the verifier, got %v", err)
		}
		if _, err := reg.Install("hello", "", pub); err != nil {
			t.Fatal(err)
		}
	})

	t.Run("fail_closed_without_verifier", func(t *testing.T) {
		rr, err := Open(filepath.Join(t.TempDir(), "reg"), WithoutVerifierDiscovery(), RequireExternalVerifier())
		if err != nil {
			t.Fatal(err)
		}
		if _, err := rr.Publish(pkg, priv); !errors.Is(err, ErrAdmission) {
			t.Fatalf("want fail-closed ErrAdmission, got %v", err)
		}
		rr, _ = Open(filepath.Join(t.TempDir(), "reg"), WithVerifier(filepath.Join(t.TempDir(), "missing-binary")))
		if _, err := rr.Publish(pkg, priv); !errors.Is(err, ErrAdmission) {
			t.Fatalf("missing verifier binary must reject, got %v", err)
		}
	})

	t.Run("in_process_gate_only_when_not_required", func(t *testing.T) {
		rr, err := Open(filepath.Join(t.TempDir(), "reg"), WithoutVerifierDiscovery())
		if err != nil {
			t.Fatal(err)
		}
		if rr.Verifier() != "" {
			t.Fatal("discovery should be off")
		}
		if _, err := rr.Publish(pkg, priv); err != nil {
			t.Fatalf("pkgcert.Verify gate alone should admit: %v", err)
		}
	})
}

func TestVerifyAllReportsOrphanBlobs(t *testing.T) {
	r := open(t)
	pub, priv := keys(t)
	if _, err := r.Publish(mkPkg(t, "hello", "println(1)\n", kernel.StatusProved), priv); err != nil {
		t.Fatal(err)
	}
	os.WriteFile(filepath.Join(r.Dir(), "blobs", strings.Repeat("a", 64)+".pkg.json"), []byte("junk"), 0o644)
	rep, err := r.VerifyAll(pub)
	if err != nil {
		t.Fatalf("orphans are reported, not fatal: %v", err)
	}
	if len(rep.Orphans) != 1 {
		t.Fatalf("orphans = %v", rep.Orphans)
	}
}

func TestConcurrentPublishIsSafe(t *testing.T) {
	r := open(t)
	pub, priv := keys(t)
	var wg sync.WaitGroup
	errs := make(chan error, 8)
	for i := 0; i < 8; i++ {
		wg.Add(1)
		go func(i int) {
			defer wg.Done()
			p := mkPkg(t, fmt.Sprintf("pkg%d", i), fmt.Sprintf("println(%d)\n", i), kernel.StatusProved)
			_, err := r.Publish(p, priv)
			errs <- err
		}(i)
	}
	wg.Wait()
	close(errs)
	for err := range errs {
		if err != nil {
			t.Fatal(err)
		}
	}
	rep, err := r.VerifyAll(pub)
	if err != nil || len(rep.Entries) != 8 {
		t.Fatalf("VerifyAll: %v %d", err, len(rep.Entries))
	}
}
