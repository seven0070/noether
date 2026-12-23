package repair

import (
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/sandbox"
)

func TestRepairRecordsAndEnforcesStrictSandboxPolicy(t *testing.T) {
	requireSeal(t)
	res, err := AttemptWith(keplerFile, Options{NoetherBin: testBin(t)})
	if err != nil || !res.Repaired {
		t.Fatalf("kepler: %+v %v", res, err)
	}
	rec := res.SandboxPolicy
	if rec == nil || !rec.Enforced || rec.AllowUnsandboxedCommands || rec.EnableWeakerNestedSandbox || rec.NetworkAllowed ||
		rec.SHA256 != sandbox.StrictPolicy().Digest() || rec.Mode != res.SandboxMode || rec.Schema != sandbox.PolicySchema {
		t.Fatalf("strict policy not recorded in the result: %+v", rec)
	}
}

func TestRepairRefusesWeakerPolicies(t *testing.T) {
	bin := testBin(t)
	cases := map[string]func(*sandbox.Policy){
		"allow unsandboxed commands": func(p *sandbox.Policy) { p.AllowUnsandboxedCommands = true },
		"excluded commands":          func(p *sandbox.Policy) { p.ExcludedCommands = []string{"noether"} },
		"weaker nested sandbox":      func(p *sandbox.Policy) { p.EnableWeakerNestedSandbox = true },
		"sandbox disabled":           func(p *sandbox.Policy) { p.Enabled = false },
		"network domains":            func(p *sandbox.Policy) { p.Network.AllowedDomains = []string{"example.com"} },
	}
	for name, loosen := range cases {
		pol := sandbox.StrictPolicy()
		loosen(&pol)
		p := writeTemp(t, "k.noe", readFile(t, keplerFile))
		res, err := AttemptWith(p, Options{NoetherBin: bin, Policy: &pol, Apply: true})
		var se *SealError
		if !errors.As(err, &se) || !strings.Contains(err.Error(), "weaker policy") || res.Repaired || res.Applied {
			t.Fatalf("%s: weaker policy must fail closed with *SealError, got err=%v res=%+v", name, err, res)
		}
		if readFile(t, p) != readFile(t, keplerFile) {
			t.Fatalf("%s: file modified", name)
		}
	}
}

// No unsandboxed fallback and no weaker nested sandbox: every weaker mode is refused by the policy
// layer too (not only by the mode check).
func TestPolicyRefusesWeakerNestedModes(t *testing.T) {
	pol := sandbox.StrictPolicy()
	for _, m := range []sandbox.IsolationMode{sandbox.ModeTempdirFallback, sandbox.ModeUserNetPidPrlimit, sandbox.ModeBwrapPrlimit, sandbox.ModeBwrap} {
		if err := pol.Admit(m); err == nil {
			t.Fatalf("mode %s must be refused", m)
		}
		p := writeTemp(t, "k.noe", readFile(t, keplerFile))
		if _, err := AttemptWith(p, Options{NoetherBin: testBin(t), SandboxMode: m}); err == nil {
			t.Fatalf("mode %s: repair must fail closed", m)
		}
	}
}

func TestSealedVerifierZeroPolicyFallsBackToStrictNotToNone(t *testing.T) {
	requireSeal(t)
	v := sealedVerifier{bin: testBin(t), timeout: 60e9, forceMode: sandbox.ModeTempdirFallback}
	f := filepath.Join(t.TempDir(), "x.noe")
	os.WriteFile(f, []byte("println(1)\n"), 0o600)
	if _, err := v.Verify(f); err == nil {
		t.Fatal("a weak forced mode must never execute")
	}
}
