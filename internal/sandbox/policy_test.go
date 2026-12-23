package sandbox

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The shape of the strict Claude Code sandbox settings (settings-bash-sandbox.json).
const strictSettings = `{
  "allowManagedPermissionRulesOnly": true,
  "sandbox": {
    "enabled": true,
    "autoAllowBashIfSandboxed": false,
    "allowUnsandboxedCommands": false,
    "excludedCommands": [],
    "network": {"allowUnixSockets": [], "allowAllUnixSockets": false, "allowLocalBinding": false, "allowedDomains": [], "httpProxyPort": null, "socksProxyPort": null},
    "enableWeakerNestedSandbox": false
  }
}`

func TestStrictPolicyIsStrictAndStable(t *testing.T) {
	p := StrictPolicy()
	if err := p.Validate(); err != nil {
		t.Fatalf("strict policy must validate: %v", err)
	}
	if !p.Enabled || p.AllowUnsandboxedCommands || p.EnableWeakerNestedSandbox || len(p.ExcludedCommands) != 0 {
		t.Fatalf("not strict: %+v", p)
	}
	if p.Digest() != StrictPolicy().Digest() || len(p.Digest()) != 64 {
		t.Fatal("digest must be stable")
	}
	rec := p.Record(ModeBwrapFSNetPidPrlimit)
	if rec.Schema != PolicySchema || !rec.Enforced || rec.AllowUnsandboxedCommands || rec.EnableWeakerNestedSandbox || rec.NetworkAllowed || rec.SHA256 != p.Digest() {
		t.Fatalf("bad record: %+v", rec)
	}
}

func TestAdmitRefusesEveryWeakerMode(t *testing.T) {
	p := StrictPolicy()
	for _, m := range []IsolationMode{ModeTempdirFallback, ModeUserNetPid, ModeUserNetPidPrlimit, ModeBwrap, ModeBwrapPrlimit, "", "made-up-mode"} {
		err := p.Admit(m)
		pe, ok := err.(*PolicyError)
		if !ok || !strings.Contains(pe.Error(), "weaker") {
			t.Fatalf("mode %q must be refused as weaker, got %v", m, err)
		}
	}
	for _, m := range []IsolationMode{ModeBwrapFSNetPid, ModeBwrapFSNetPidPrlimit} {
		if err := p.Admit(m); err != nil {
			t.Fatalf("mode %q must be admitted: %v", m, err)
		}
	}
}

func TestParsePolicyAcceptsStrictClaudeSettingsAndRejectsLoosening(t *testing.T) {
	p, err := ParsePolicy([]byte(strictSettings))
	if err != nil || p.Digest() != StrictPolicy().Digest() {
		t.Fatalf("strict Claude-style settings must parse to the strict policy: %v %+v", err, p)
	}
	// an empty/omitted document means strict
	if p, err = ParsePolicy([]byte("{}")); err != nil || p.Validate() != nil {
		t.Fatalf("{} must be strict: %v", err)
	}
	loosen := map[string]string{
		"disabled":                 `{"sandbox":{"enabled":false}}`,
		"allowUnsandboxedCommands": `{"sandbox":{"allowUnsandboxedCommands":true}}`,
		"excludedCommands":         `{"sandbox":{"excludedCommands":["git"]}}`,
		"weakerNested":             `{"sandbox":{"enableWeakerNestedSandbox":true}}`,
		"autoAllow":                `{"sandbox":{"autoAllowBashIfSandboxed":true}}`,
		"domains":                  `{"sandbox":{"network":{"allowedDomains":["example.com"]}}}`,
		"unixSockets":              `{"sandbox":{"network":{"allowUnixSockets":["/var/run/docker.sock"]}}}`,
		"allUnix":                  `{"sandbox":{"network":{"allowAllUnixSockets":true}}}`,
		"localBinding":             `{"sandbox":{"network":{"allowLocalBinding":true}}}`,
		"proxy":                    `{"sandbox":{"network":{"httpProxyPort":8080}}}`,
		"bare weaker":              `{"allowUnsandboxedCommands":true}`,
	}
	for name, doc := range loosen {
		if _, err := ParsePolicy([]byte(doc)); err == nil || !strings.Contains(err.Error(), "refusing a weaker policy") {
			t.Fatalf("%s: a policy that loosens the sandbox must be refused, got %v", name, err)
		}
	}
	// unknown keys and junk fail closed
	for _, doc := range []string{`{"sandbox":{"allowSomethingNew":true}}`, "not json", `{"sandbox":{"enabled":"yes"}}`} {
		if _, err := ParsePolicy([]byte(doc)); err == nil {
			t.Fatalf("%q must be rejected (fail closed)", doc)
		}
	}
	// Validate also refuses a hand-built weaker policy, including the zero value
	weaker := StrictPolicy()
	weaker.AllowUnsandboxedCommands = true
	for _, w := range []Policy{{}, weaker} {
		if w.Validate() == nil || w.Admit(ModeBwrapFSNetPidPrlimit) == nil {
			t.Fatalf("weaker policy %+v must not admit anything", w)
		}
	}
}

func TestLoadPolicyFile(t *testing.T) {
	dir := t.TempDir()
	good := filepath.Join(dir, "good.json")
	os.WriteFile(good, []byte(strictSettings), 0o600)
	if _, err := LoadPolicy(good); err != nil {
		t.Fatal(err)
	}
	if _, err := LoadPolicy(filepath.Join(dir, "missing.json")); err == nil {
		t.Fatal("missing policy file must fail closed")
	}
}

// A policy refusal must happen BEFORE anything runs: the command that would have been executed in
// the host-visible fallback mode never starts.
func TestRunInSandboxPolicyRefusesWeakModeAndRunsNothing(t *testing.T) {
	marker := filepath.Join(t.TempDir(), "ran")
	pol := StrictPolicy()
	for _, m := range []IsolationMode{ModeTempdirFallback, ModeUserNetPid, ModeBwrap} {
		r := RunInSandbox(SandboxSpec{Argv: []string{"/usr/bin/touch", marker}, ForceMode: m, Policy: &pol})
		if !r.PolicyDenied || r.ExitCode != -1 || !strings.Contains(r.Error, "sandbox policy") || r.IsolationMode != m {
			t.Fatalf("mode %s: policy must refuse before running: %+v", m, r)
		}
		if _, err := os.Stat(marker); err == nil {
			t.Fatalf("mode %s: the command ran despite the policy", m)
		}
	}
	// a weaker policy is itself refused
	weak := StrictPolicy()
	weak.AllowUnsandboxedCommands = true
	r := RunInSandbox(SandboxSpec{Argv: []string{"/usr/bin/touch", marker}, ForceMode: ModeTempdirFallback, Policy: &weak})
	if !r.PolicyDenied {
		t.Fatalf("a weaker policy must not unlock the fallback: %+v", r)
	}
	if _, err := os.Stat(marker); err == nil {
		t.Fatal("ran under a weaker policy")
	}
}

func TestRunInSandboxPolicyAdmitsBwrapFS(t *testing.T) {
	if !DetectIsolationMode().IsBwrapFS() {
		t.Skip("bwrap filesystem sandbox unavailable")
	}
	pol := StrictPolicy()
	r := RunInSandbox(SandboxSpec{Argv: []string{"/bin/echo", "hi"}, Policy: &pol})
	if r.PolicyDenied || r.ExitCode != 0 || strings.TrimSpace(r.Stdout) != "hi" {
		t.Fatalf("strict policy must admit the sealed sandbox: %+v", r)
	}
}
