package rsi

import (
	"os"
	"path/filepath"
	"testing"

	"noether/internal/swarm"
)

// RSI drives the sandboxed swarm; under the strict sandbox policy a weaker isolation mode must make
// the whole run refuse (an error plus a NOOP record), never downgrade, never report "all verified",
// and never touch or "repair" the targets.
func TestEngineRefusesWeakerIsolationModes(t *testing.T) {
	bin := needBin(t)
	for _, mode := range []swarm.IsolationMode{swarm.ModeTempdirFallback, swarm.ModeUserNetPid, swarm.ModeUserNetPidPrlimit, swarm.ModeBwrap} {
		dir := t.TempDir()
		kepler := copyTo(t, dir, keplerSrc)
		orig, _ := os.ReadFile(kepler)
		logPath := filepath.Join(dir, "rsi.jsonl")
		proposed := false
		prop := func(int, []swarm.TargetResult, []string) ([]Patch, error) {
			proposed = true
			return nil, nil
		}
		res, err := RunEngine(RSIConfig{Targets: []string{kepler}, NoetherBin: bin, LogPath: logPath, ForceMode: mode, Proposer: prop})
		if err == nil {
			t.Fatalf("%s: RunEngine must refuse a weaker sandbox mode, got %+v", mode, res)
		}
		if proposed || res.Promoted != 0 || res.RolledBack != 0 {
			t.Errorf("%s: refused run must not propose/promote: proposed=%v %+v", mode, proposed, res)
		}
		if res.Final.PassedTargets != 0 || res.Final.TCBVerified {
			t.Errorf("%s: refused run must not report verified work: %+v", mode, res.Final)
		}
		if b, _ := os.ReadFile(kepler); string(b) != string(orig) {
			t.Errorf("%s: target modified", mode)
		}
		its := readLog(t, logPath)
		if len(its) != 1 || its[0].Decision != DecisionNoop {
			t.Errorf("%s: want one NOOP audit record, got %+v", mode, its)
		}
	}
}
