package swarm

import (
	"os"
	"path/filepath"
	"testing"

	"noether/internal/kernel"
	"noether/internal/sandbox"
)

// markerBin is a stand-in "noether" that records that it was executed. Under the strict policy a
// refused swarm must never run it.
func markerBin(t *testing.T) (bin, marker string) {
	t.Helper()
	dir := t.TempDir()
	marker = filepath.Join(dir, "executed")
	bin = filepath.Join(dir, "fake-noether")
	script := "#!/bin/sh\necho ran > " + marker + "\necho '{\"status\":\"ok\"}'\n"
	if err := os.WriteFile(bin, []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	return bin, marker
}

// Every mode weaker than bwrap+fs+net+pid isolation is refused by the swarm, whatever the host
// supports: workers never start, nothing runs, no sandbox directory is created.
func TestRunSandboxedRefusesEveryWeakerMode(t *testing.T) {
	bin, marker := markerBin(t)
	target := "../../examples/01_collatz_sieve.noe"
	for _, mode := range []IsolationMode{ModeUserNetPidPrlimit, ModeUserNetPid, ModeBwrapPrlimit, ModeBwrap, ModeTempdirFallback, "bogus"} {
		before := tmpSet(t)
		for _, auto := range []bool{false, true} {
			rep := RunSandboxed([]string{target, "../../testdata/fail/01_unit_mismatch_kepler.noe"},
				Options{Workers: 2, NoetherBin: bin, ForceMode: mode, AutoRepair: auto})
			if rep.Passed != 0 || rep.Refuted != 2 || rep.PolicyDenied != 2 || rep.Policy != nil {
				t.Fatalf("%s: weaker mode must be refused: %+v", mode, rep)
			}
			for _, r := range rep.Results {
				if !r.PolicyDenied || r.Passed || r.Status != kernel.StatusUnknown || r.ExitCode != -1 || r.Error == "" || r.SandboxDir != "" || r.Repaired {
					t.Errorf("%s: bad refusal record %+v", mode, r)
				}
			}
		}
		if _, err := os.Stat(marker); err == nil {
			t.Fatalf("%s: the target command was executed in a weaker mode", mode)
		}
		assertNoLeaks(t, before)
	}
}

// A policy file that loosens anything is refused as a whole, even on a host that has bwrap.
func TestRunSandboxedRefusesWeakerPolicy(t *testing.T) {
	bin, marker := markerBin(t)
	for name, mut := range map[string]func(*sandbox.Policy){
		"unsandboxed": func(p *sandbox.Policy) { p.AllowUnsandboxedCommands = true },
		"excluded":    func(p *sandbox.Policy) { p.ExcludedCommands = []string{"noether"} },
		"weaker":      func(p *sandbox.Policy) { p.EnableWeakerNestedSandbox = true },
		"disabled":    func(p *sandbox.Policy) { p.Enabled = false },
		"network":     func(p *sandbox.Policy) { p.Network.AllowedDomains = []string{"example.com"} },
	} {
		pol := sandbox.StrictPolicy()
		mut(&pol)
		rep := RunSandboxed([]string{"../../examples/01_collatz_sieve.noe"},
			Options{NoetherBin: bin, ForceMode: ModeBwrapFSNetPidPrlimit, Policy: &pol})
		if rep.Passed != 0 || rep.PolicyDenied != 1 || !rep.Results[0].PolicyDenied {
			t.Errorf("%s: weaker policy must be refused: %+v", name, rep)
		}
	}
	if _, err := os.Stat(marker); err == nil {
		t.Fatal("command executed under a weaker policy")
	}
}

// The strongest modes are admitted and run; the policy is recorded in the report.
func TestRunSandboxedAdmitsStrictModesAndRecordsPolicy(t *testing.T) {
	if !DetectIsolationMode().IsBwrapFS() {
		t.Skip("host has no bwrap filesystem isolation; refusal is covered by TestRunSandboxedRefusesEveryWeakerMode")
	}
	bin, marker := markerBin(t)
	for _, mode := range []IsolationMode{ModeBwrapFSNetPidPrlimit, ModeBwrapFSNetPid} {
		os.Remove(marker)
		rep := RunSandboxed([]string{"../../examples/01_collatz_sieve.noe"}, Options{Workers: 1, NoetherBin: bin, ForceMode: mode})
		if rep.PolicyDenied != 0 || rep.Policy == nil || rep.Policy.Mode != string(mode) || !rep.Policy.Enforced {
			t.Fatalf("%s must be admitted with a recorded policy: %+v", mode, rep)
		}
		if len(rep.Results) != 1 || rep.Results[0].PolicyDenied {
			t.Fatalf("%s: %+v", mode, rep.Results)
		}
	}
}
