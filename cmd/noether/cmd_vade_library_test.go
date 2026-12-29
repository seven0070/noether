package main

import (
	"bytes"
	"encoding/json"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/vade"
)

const (
	cliTestHelperASource = `namespace NoetherLib.HelperA

theorem helper_a_sq_mod4 (n : Nat) : (n * n) % 4 = 0 ∨ (n * n) % 4 = 1 := by
  rw [Nat.mul_mod]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  match n % 4, hlt with
  | 0, _ => left; decide
  | 1, _ => right; decide
  | 2, _ => left; decide
  | 3, _ => right; decide

end NoetherLib.HelperA
`

	cliTestDependentBSource = `import NoetherLib.HelperA

namespace NoetherLib.DependentB

theorem dependent_b_sum_two_sq (a b : Nat) : (a * a + b * b) % 4 ≠ 3 := by
  have ha := NoetherLib.HelperA.helper_a_sq_mod4 a
  have hb := NoetherLib.HelperA.helper_a_sq_mod4 b
  omega

end NoetherLib.DependentB
`
)

func TestVADELibraryHelpAndValidationCLI(t *testing.T) {
	// Verify vade help lists all 4 library subcommands.
	origStderr := os.Stderr
	r, w, err := os.Pipe()
	if err != nil {
		t.Fatalf("os.Pipe: %v", err)
	}
	os.Stderr = w
	helpCode := cmdVADE([]string{"help"})
	_ = w.Close()
	os.Stderr = origStderr
	var buf bytes.Buffer
	_, _ = io.Copy(&buf, r)
	_ = r.Close()
	helpOut := buf.String()
	if helpCode != 0 {
		t.Fatalf("vade help exit=%d, want 0", helpCode)
	}
	for _, sub := range []string{"lib-promote", "lib-status", "lib-rollback", "lib-lock"} {
		if !strings.Contains(helpOut, sub) {
			t.Fatalf("expected %q in vade help output", sub)
		}
	}

	// Verify invalid flag combinations fail cleanly with exit 2.
	invalidCalls := [][]string{
		{"lib-promote"},
		{"lib-promote", "--module=HelperA"},
		{"lib-promote", "--module=HelperA", "--file=a.lean", "--source=theorem t : True := trivial"},
		{"lib-promote", "--module=HelperA", "--source=theorem t : True := trivial", "--timeout=0"},
		{"lib-rollback"},
	}
	for _, args := range invalidCalls {
		if code := cmdVADE(args); code != 2 {
			t.Fatalf("cmdVADE(%v) exit=%d, want 2", args, code)
		}
	}

	// Verify uninitialized lib-status --verify --json succeeds cleanly.
	tmpHome := t.TempDir()
	code, out := captureStdoutForVADECoveringTest(t, func() int {
		return cmdVADE([]string{"lib-status", "--home=" + tmpHome, "--verify=true", "--json"})
	})
	if code != 0 {
		t.Fatalf("lib-status on empty home exit=%d, want 0\nstdout:\n%s", code, out)
	}
	var st vade.LibraryStatusReport
	if err := json.Unmarshal([]byte(out), &st); err != nil {
		t.Fatalf("unmarshal lib-status json: %v\nstdout:\n%s", err, out)
	}
	if st.Initialized || !st.Intact || !st.LedgerIntact {
		t.Fatalf("unexpected empty lib-status: %+v", st)
	}

	// Verify baseline lib-lock on empty home works without Lean and seals all 12 OPEN_UNSOLVED.
	tmpLock := filepath.Join(t.TempDir(), "baseline.lock.json")
	lakeDir := filepath.Join("..", "..", "substrate")
	lockCode, lockOut := captureStdoutForVADECoveringTest(t, func() int {
		return cmdVADE([]string{"lib-lock", "--home=" + tmpHome, "--out=" + tmpLock, "--lake-dir=" + lakeDir, "--json"})
	})
	if lockCode != 0 {
		t.Fatalf("baseline lib-lock exit=%d, want 0\nstdout:\n%s", lockCode, lockOut)
	}
	var lock vade.LibraryReleaseLock
	if err := json.Unmarshal([]byte(lockOut), &lock); err != nil {
		t.Fatalf("unmarshal baseline lib-lock json: %v\nstdout:\n%s", err, lockOut)
	}
	if err := vade.VerifyLibraryReleaseLock(&lock); err != nil {
		t.Fatalf("VerifyLibraryReleaseLock failed: %v", err)
	}
	if lock.ActiveLibraryHash != "" {
		t.Fatalf("expected empty active_library_hash for baseline, got %q", lock.ActiveLibraryHash)
	}

	// Verify committed repo-root library.lock.json is valid and honest.
	repoLockPath := filepath.Join("..", "..", "library.lock.json")
	if raw, rerr := os.ReadFile(repoLockPath); rerr == nil {
		var repoLock vade.LibraryReleaseLock
		if err := json.Unmarshal(raw, &repoLock); err != nil {
			t.Fatalf("parse repo library.lock.json: %v", err)
		}
		if err := vade.VerifyLibraryReleaseLock(&repoLock); err != nil {
			t.Fatalf("repo library.lock.json failed VerifyLibraryReleaseLock: %v", err)
		}
	}
}

func TestVADELibraryCrossRestartCompoundingCLI(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	lakeDir := findSubstrateDirForPilotCLITest(t)

	repoRoot, err := filepath.Abs(filepath.Join("..", ".."))
	if err != nil {
		t.Fatalf("resolve repo root: %v", err)
	}

	// Build the real noether CLI binary into t.TempDir().
	binDir := t.TempDir()
	binPath := filepath.Join(binDir, "noether")
	buildCmd := exec.Command("go", "build", "-o", binPath, ".")
	if out, err := buildCmd.CombinedOutput(); err != nil {
		t.Fatalf("go build noether binary failed: %v\n%s", err, string(out))
	}

	tempHome := t.TempDir()
	srcDir := t.TempDir()
	helperAPath := filepath.Join(srcDir, "HelperA.lean")
	dependentBPath := filepath.Join(srcDir, "DependentB.lean")
	if err := os.WriteFile(helperAPath, []byte(cliTestHelperASource), 0o644); err != nil {
		t.Fatalf("write HelperA.lean: %v", err)
	}
	if err := os.WriteFile(dependentBPath, []byte(cliTestDependentBSource), 0o644); err != nil {
		t.Fatalf("write DependentB.lean: %v", err)
	}

	runNoether := func(args ...string) (string, string, error) {
		cmd := exec.Command(binPath, args...)
		cmd.Env = append(os.Environ(), "NOETHER_HOME="+tempHome)
		var stdout, stderr bytes.Buffer
		cmd.Stdout = &stdout
		cmd.Stderr = &stderr
		err := cmd.Run()
		return stdout.String(), stderr.String(), err
	}

	// Process 1: promote HelperA -> hashA, then process exits.
	out1, err1, runErr1 := runNoether(
		"vade", "lib-promote",
		"--module=HelperA",
		"--file="+helperAPath,
		"--receipt=rcpt-A",
		"--lean-bin="+leanBin,
		"--lake-dir="+lakeDir,
		"--json",
	)
	if runErr1 != nil {
		t.Fatalf("Process 1 lib-promote HelperA failed: %v\nstdout:\n%s\nstderr:\n%s", runErr1, out1, err1)
	}
	var resA vade.LibraryPromoteResult
	if err := json.Unmarshal([]byte(out1), &resA); err != nil {
		t.Fatalf("unmarshal Process 1 json: %v\nstdout:\n%s", err, out1)
	}
	if !resA.Promoted || !resA.Activated || resA.LibraryHash == "" || resA.ParentHash != "" {
		t.Fatalf("unexpected Process 1 result: %+v", resA)
	}
	hashA := resA.LibraryHash

	// Process 2 (after restart!): promote DependentB importing NoetherLib.HelperA -> hashB.
	out2, err2, runErr2 := runNoether(
		"vade", "lib-promote",
		"--module=DependentB",
		"--file="+dependentBPath,
		"--receipt=rcpt-B",
		"--lean-bin="+leanBin,
		"--lake-dir="+lakeDir,
		"--json",
	)
	if runErr2 != nil {
		t.Fatalf("Process 2 lib-promote DependentB failed: %v\nstdout:\n%s\nstderr:\n%s", runErr2, out2, err2)
	}
	var resB vade.LibraryPromoteResult
	if err := json.Unmarshal([]byte(out2), &resB); err != nil {
		t.Fatalf("unmarshal Process 2 json: %v\nstdout:\n%s", err, out2)
	}
	if !resB.Promoted || !resB.Activated {
		t.Fatalf("expected Process 2 promoted=true activated=true, got %+v", resB)
	}
	if resB.ParentHash != hashA || resB.LibraryHash == "" || resB.LibraryHash == hashA {
		t.Fatalf("expected parent_hash=%q and library_hash!=%q, got parent=%q hash=%q",
			hashA, hashA, resB.ParentHash, resB.LibraryHash)
	}
	hashB := resB.LibraryHash

	// Process 3: grand-unify with NOETHER_HOME sees active library hashB, 2 modules, intact=true, and 12/12 OPEN_UNSOLVED.
	tmpOut := t.TempDir()
	out3, err3, runErr3 := runNoether(
		"vade", "grand-unify",
		"--subject="+repoRoot,
		"--out="+tmpOut,
		"--lake-dir="+lakeDir,
		"--verify-lean=false",
		"--json",
	)
	if runErr3 != nil {
		t.Fatalf("Process 3 grand-unify failed: %v\nstdout:\n%s\nstderr:\n%s", runErr3, out3, err3)
	}
	var unifyRep vade.GrandUnifyReport
	if err := json.Unmarshal([]byte(out3), &unifyRep); err != nil {
		t.Fatalf("unmarshal Process 3 grand-unify json: %v\nstdout:\n%s", err, out3)
	}
	if unifyRep.ActiveLibraryHash != hashB || unifyRep.ActiveLibraryModules != 2 || !unifyRep.ActiveLibraryIntact {
		t.Fatalf("grand-unify library mismatch: hash=%q (want %q) modules=%d (want 2) intact=%v",
			unifyRep.ActiveLibraryHash, hashB, unifyRep.ActiveLibraryModules, unifyRep.ActiveLibraryIntact)
	}
	if !unifyRep.OpenConjectureHonesty || len(unifyRep.OpenConjectureStatuses) != 12 {
		t.Fatalf("expected 12 OPEN_UNSOLVED conjectures, got honesty=%v count=%d",
			unifyRep.OpenConjectureHonesty, len(unifyRep.OpenConjectureStatuses))
	}
	for id, st := range unifyRep.OpenConjectureStatuses {
		if st != "OPEN_UNSOLVED" {
			t.Fatalf("OpenConjectureStatuses[%q] = %q, want OPEN_UNSOLVED", id, st)
		}
	}

	// Tamper a byte in versions/<hashB>/NoetherLib/DependentB.lean and verify Process 4 fails closed.
	targetFile := filepath.Join(tempHome, "library", "versions", hashB, "NoetherLib", "DependentB.lean")
	if err := os.Chmod(targetFile, 0o644); err != nil {
		t.Fatalf("chmod DependentB.lean for tamper simulation: %v", err)
	}
	origBytes, err := os.ReadFile(targetFile)
	if err != nil {
		t.Fatalf("read DependentB.lean: %v", err)
	}
	if err := os.WriteFile(targetFile, append(origBytes, '\n'), 0o644); err != nil {
		t.Fatalf("tamper DependentB.lean: %v", err)
	}

	// Process 4: lib-status --verify --json MUST exit non-zero and report intact=false.
	out4, err4, runErr4 := runNoether("vade", "lib-status", "--verify", "--json")
	if runErr4 == nil {
		t.Fatalf("Process 4 lib-status --verify succeeded on tampered library, expected non-zero exit\nstdout:\n%s", out4)
	}
	var stTampered vade.LibraryStatusReport
	if err := json.Unmarshal([]byte(out4), &stTampered); err != nil {
		t.Fatalf("unmarshal Process 4 json: %v\nstdout:\n%s\nstderr:\n%s", err, out4, err4)
	}
	if stTampered.Intact {
		t.Fatalf("expected intact=false on tampered library, got %+v", stTampered)
	}

	// Process 5: lib-rollback --to=<hashA> --json restores clean hashA.
	out5, err5, runErr5 := runNoether("vade", "lib-rollback", "--to="+hashA, "--json")
	if runErr5 != nil {
		t.Fatalf("Process 5 lib-rollback failed: %v\nstdout:\n%s\nstderr:\n%s", runErr5, out5, err5)
	}
	var stRolled vade.LibraryStatusReport
	if err := json.Unmarshal([]byte(out5), &stRolled); err != nil {
		t.Fatalf("unmarshal Process 5 json: %v\nstdout:\n%s", err, out5)
	}
	if stRolled.ActiveLibraryHash != hashA || !stRolled.Intact || !stRolled.LedgerIntact {
		t.Fatalf("unexpected rollback status: %+v", stRolled)
	}

	// Process 6: lib-lock --out=<tmpLock> --json writes valid lock pinning hashA.
	tmpLock := filepath.Join(t.TempDir(), "library.lock.json")
	out6, err6, runErr6 := runNoether("vade", "lib-lock", "--out="+tmpLock, "--json")
	if runErr6 != nil {
		t.Fatalf("Process 6 lib-lock failed: %v\nstdout:\n%s\nstderr:\n%s", runErr6, out6, err6)
	}
	var lockRep vade.LibraryReleaseLock
	if err := json.Unmarshal([]byte(out6), &lockRep); err != nil {
		t.Fatalf("unmarshal Process 6 json: %v\nstdout:\n%s", err, out6)
	}
	if lockRep.ActiveLibraryHash != hashA || lockRep.LockSHA256 == "" {
		t.Fatalf("unexpected lock report: %+v", lockRep)
	}
	if err := vade.VerifyLibraryReleaseLock(&lockRep); err != nil {
		t.Fatalf("VerifyLibraryReleaseLock failed: %v", err)
	}
	diskBytes, err := os.ReadFile(tmpLock)
	if err != nil {
		t.Fatalf("read written lock file: %v", err)
	}
	var diskLock vade.LibraryReleaseLock
	if err := json.Unmarshal(diskBytes, &diskLock); err != nil {
		t.Fatalf("parse written lock file: %v", err)
	}
	if diskLock.LockSHA256 != lockRep.LockSHA256 || diskLock.ActiveLibraryHash != hashA {
		t.Fatalf("disk lock mismatch: %+v", diskLock)
	}
}
