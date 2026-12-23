package main

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"time"

	"noether/internal/cells"
	"noether/internal/codegen"
	"noether/internal/crosscheck"
	"noether/internal/effects"
	"noether/internal/envelope"
	"noether/internal/eval"
	"noether/internal/kernel"
	"noether/internal/pde"
	"noether/internal/pkgcert"
	"noether/internal/rattlebridge"
	"noether/internal/registry"
	"noether/internal/repair"
	"noether/internal/rsi"
	"noether/internal/sandbox"
	"noether/internal/selfhost"
	"noether/internal/shortcuts"
	"noether/internal/solverbridge"
	"noether/internal/swarm"
	"noether/internal/transval"
)

func cmdSolveExt(args []string) int {
	cnf := ""
	solver := ""
	argTpl := "{cnf} {drat}"
	for _, a := range args {
		switch {
		case strings.HasPrefix(a, "--solver="):
			solver = strings.TrimPrefix(a, "--solver=")
		case strings.HasPrefix(a, "--args="):
			argTpl = strings.TrimPrefix(a, "--args=")
		case !strings.HasPrefix(a, "-") && cnf == "":
			cnf = a
		}
	}
	if cnf == "" || solver == "" {
		fmt.Fprintln(os.Stderr, "usage: noether solve-ext <file.cnf> --solver=<bin> [--args=\"{cnf} {drat}\"]")
		return 2
	}
	t0 := time.Now()
	res, err := solverbridge.RunExternalDRAT(context.Background(), solver, strings.Fields(argTpl), cnf, 30*time.Second)
	if err != nil {
		fmt.Fprintf(os.Stderr, "solve-ext error: %v\n", err)
		return 1
	}
	recordLedgerMove("solve-ext", cnf, string(res.VerifiedStatus), t0, res.Verdict.DigestSHA256, "", res.Verdict.Error)
	if !res.Verdict.Valid {
		fmt.Fprintf(os.Stderr, "EXTERNAL SOLVER REJECTED (%s): status=%s err=%s\n", solver, res.VerifiedStatus, res.Verdict.Error)
		return 1
	}
	fmt.Printf("EXTERNAL SOLVER VERIFIED (%s): status=%s elapsed=%.1fms digest=%s\n",
		solver, res.VerifiedStatus, res.ElapsedMs, res.Verdict.DigestSHA256[:12])
	return 0
}

func cmdShortcuts(args []string) int {
	libPath := ".noether-shortcuts.json"
	if p := os.Getenv("NOETHER_SHORTCUTS"); p != "" {
		libPath = p
	}
	if len(args) == 0 || args[0] == "list" {
		lib, err := shortcuts.Load(libPath)
		if err != nil {
			fmt.Fprintf(os.Stderr, "shortcuts error: %v\n", err)
			return 1
		}
		fmt.Printf("Noether Verified Shortcuts (%s): %d entries\n", libPath, len(lib.Shortcuts))
		for _, s := range lib.Shortcuts {
			fmt.Printf("  [%s] %-10s %s (from %s, hits=%d)\n", s.Status, s.Rule, s.GoalNorm, s.SourceTarget, s.Hits)
		}
		return 0
	}
	switch args[0] {
	case "harvest":
		if len(args) < 2 {
			fmt.Fprintln(os.Stderr, "usage: noether shortcuts harvest <cert.json>")
			return 2
		}
		cb, err := os.ReadFile(args[1])
		if err != nil {
			fmt.Fprintf(os.Stderr, "read cert: %v\n", err)
			return 1
		}
		var c kernel.Cert
		if err := json.Unmarshal(cb, &c); err != nil {
			fmt.Fprintf(os.Stderr, "parse cert: %v\n", err)
			return 1
		}
		lib, err := shortcuts.Load(libPath)
		if err != nil {
			fmt.Fprintf(os.Stderr, "load library: %v\n", err)
			return 1
		}
		added, err := lib.HarvestCert(args[1], &c)
		if err != nil {
			fmt.Fprintf(os.Stderr, "harvest failed: %v\n", err)
			return 1
		}
		if err := shortcuts.Save(libPath, lib); err != nil {
			fmt.Fprintf(os.Stderr, "save library: %v\n", err)
			return 1
		}
		fmt.Printf("harvested %d verified shortcuts from %s (total=%d)\n", added, args[1], len(lib.Shortcuts))
		return 0
	case "lookup":
		if len(args) < 2 {
			fmt.Fprintln(os.Stderr, "usage: noether shortcuts lookup <goal>")
			return 2
		}
		lib, err := shortcuts.Load(libPath)
		if err != nil {
			fmt.Fprintf(os.Stderr, "load library: %v\n", err)
			return 1
		}
		sc, ok := lib.Lookup(strings.Join(args[1:], " "))
		if !ok {
			fmt.Println("NO SHORTCUT MATCH")
			return 1
		}
		_ = shortcuts.Save(libPath, lib)
		fmt.Printf("SHORTCUT HIT [%s] rule=%s id=%s cert=%s\n", sc.Status, sc.Rule, sc.ID, sc.CertDigest[:12])
		return 0
	default:
		fmt.Fprintln(os.Stderr, "usage: noether shortcuts [list | harvest <cert.json> | lookup <goal>]")
		return 2
	}
}

func cmdSwarm(args []string) int {
	workers := 4
	var targets []string
	for _, a := range args {
		if strings.HasPrefix(a, "--workers=") {
			if n, err := strconv.Atoi(strings.TrimPrefix(a, "--workers=")); err == nil && n > 0 {
				workers = n
			}
		} else if !strings.HasPrefix(a, "-") {
			targets = append(targets, a)
		}
	}
	if len(targets) == 0 {
		fmt.Fprintln(os.Stderr, "usage: noether swarm [--workers=N] <file1.noe> [file2.noe ...]")
		return 2
	}
	t0 := time.Now()
	rep := swarm.Run(targets, workers)
	recordLedgerMove("swarm", fmt.Sprintf("%d-targets", len(targets)), string(rep.OverallStatus), t0, "", "", "")
	fmt.Printf("Noether Isolated Swarm (%d workers, %.1fms): %d/%d verified clean (%d auto-repaired, %d refuted, overall=%s)\n",
		rep.Workers, rep.ElapsedMs, rep.VerifiedClean, rep.TotalTargets, rep.AutoRepaired, rep.StillRefuted, rep.OverallStatus)
	for _, r := range rep.Results {
		extra := ""
		if r.Repaired {
			extra = fmt.Sprintf(" [AUTO-REPAIRED: %s]", r.Strategy)
		}
		fmt.Printf("  w%d [%s] %-42s (%.1fms)%s\n", r.WorkerID, r.Status, r.Target, r.ElapsedMs, extra)
	}
	if rep.StillRefuted > 0 {
		return 1
	}
	return 0
}

func cmdRSI(args []string) int {
	workers := 4
	var targets []string
	for _, a := range args {
		if strings.HasPrefix(a, "--workers=") {
			if n, err := strconv.Atoi(strings.TrimPrefix(a, "--workers=")); err == nil && n > 0 {
				workers = n
			}
		} else if !strings.HasPrefix(a, "-") {
			targets = append(targets, a)
		}
	}
	if len(targets) == 0 {
		fmt.Fprintln(os.Stderr, "usage: noether rsi [--workers=N] <file1.noe> [file2.noe ...]")
		return 2
	}
	t0 := time.Now()
	rep := rsi.RunCycle(1, targets, workers)
	recordLedgerMove("rsi", fmt.Sprintf("%d-targets", len(targets)), string(rep.OverallStatus), t0, "", "", rep.Summary)
	fmt.Println(rep.Summary)
	if rep.RolledBack > 0 {
		return 1
	}
	return 0
}

func cmdAuditEffects(args []string) int {
	jsonMode := false
	file := ""
	for _, a := range args {
		if a == "--json" {
			jsonMode = true
		} else if !strings.HasPrefix(a, "-") && file == "" {
			file = a
		}
	}
	if file == "" {
		fmt.Fprintln(os.Stderr, "usage: noether audit-effects <file.noe> [--json]")
		return 2
	}
	t0 := time.Now()
	rep, err := effects.Audit(file)
	if err != nil {
		fmt.Fprintf(os.Stderr, "audit-effects error: %v\n", err)
		return 1
	}
	recordLedgerMove("audit-effects", file, string(rep.Status), t0, "", "", "")
	if jsonMode {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
	} else {
		fmt.Printf("Noether Effect Boundary Audit (%s): status=%s file_effects=%v\n", rep.File, rep.Status, rep.FileEffects)
		for _, it := range rep.Items {
			fmt.Printf("  %-8s %-28s effects=%v pure=%t\n", it.Kind, it.Name, it.Effects, it.Pure)
			for _, v := range it.Violations {
				fmt.Printf("    VIOLATION: %s\n", v)
			}
		}
	}
	if rep.Status == kernel.StatusRefuted {
		return 1
	}
	return 0
}

func cmdTransval(args []string) int {
	file := ""
	outPkg := ""
	for _, a := range args {
		if strings.HasPrefix(a, "--out-pkg=") {
			outPkg = strings.TrimPrefix(a, "--out-pkg=")
		} else if !strings.HasPrefix(a, "-") && file == "" {
			file = a
		}
	}
	if file == "" {
		fmt.Fprintln(os.Stderr, "usage: noether transval <file.noe> [--out-pkg=out.pkg.json]")
		return 2
	}
	selfBin, err := os.Executable()
	if err != nil {
		selfBin = os.Args[0]
	}
	t0 := time.Now()
	rep, err := transval.Validate(selfBin, file, outPkg)
	if err != nil {
		recordLedgerMove("transval", file, "REFUTED", t0, "", "E_TRANSVAL", err.Error())
		fmt.Fprintf(os.Stderr, "TRANSVAL FAILED %s: %v\n", file, err)
		return 1
	}
	digest := ""
	if rep.Package != nil && rep.Package.Cert != nil {
		digest = rep.Package.Cert.KernelDigestSHA256
	}
	recordLedgerMove("transval", file, string(rep.VerifiedStatus), t0, digest, "", "")
	fmt.Printf("TRANSVAL VALID %s: ref_output=%q == compiled_go_output=%q (status=%s)\n",
		file, rep.RefOutput, rep.CompiledOutput, rep.VerifiedStatus)
	return 0
}

// cmdLevel10Check runs the full end-to-end Level 1 -> Level 10 verification gate
// across all hardened layers on real files in this repository.
func cmdLevel10Check(args []string) int {
	selfBin, _ := os.Executable()
	if selfBin == "" {
		selfBin = os.Args[0]
	}
	tmpDir, err := os.MkdirTemp("", "noether-l10-gate-*")
	if err != nil {
		fmt.Fprintf(os.Stderr, "temp dir error: %v\n", err)
		return 1
	}
	defer os.RemoveAll(tmpDir)

	fmt.Println("=== NOETHER LEVEL 1 -> LEVEL 10 HARDENED END-TO-END VERIFICATION GATE ===")

	// L1: Verify-cert + Move Ledger
	certPath := filepath.Join(tmpDir, "selfcheck.cert.json")
	if out, err := exec.Command(selfBin, "prove", "bootstrap/noether_selfcheck.noe", "--cert="+certPath).CombinedOutput(); err != nil {
		fmt.Fprintf(os.Stderr, "[L1 FAIL] prove bootstrap/noether_selfcheck.noe: %v\n%s", err, string(out))
		return 1
	}
	fmt.Println("[L1 PASS] Fast Verifier + Move Ledger + selfcheck theorems PROVED")

	// L2: Live Industrial External Solver (Kissat/CaDiCaL) + Zero-Trust DRAT Verification
	cnfPath := "discoveries/proofs/track_a/wr3_1_1_1_n24.cnf"
	if _, err := os.Stat(cnfPath); err != nil {
		cnfPath = filepath.Join(tmpDir, "unsat.cnf")
		_ = os.WriteFile(cnfPath, []byte("p cnf 1 2\n1 0\n-1 0\n"), 0o644)
	}
	extRes, err := solverbridge.SolveDIMACSWithBestSolver(context.Background(), cnfPath, solverbridge.Options{
		Timeout: 30 * time.Second,
	})
	if err != nil || extRes.Status != kernel.StatusProved {
		fmt.Fprintf(os.Stderr, "[L2 FAIL] industrial solver bridge: %+v %v\n", extRes, err)
		return 1
	}
	fmt.Printf("[L2 PASS] Live Industrial Solver (%s) DRAT verified by bin/noether-verify (%s, solve=%.1fms, verify=%.1fms)\n",
		extRes.Solver, extRes.Status, extRes.SolveMs, extRes.VerifyMs)

	// L3: Verified Shortcut Harvest + Normalized ResolveOrProve Cache Hit
	cb, _ := os.ReadFile(certPath)
	var scCert kernel.Cert
	_ = json.Unmarshal(cb, &scCert)
	lib := &shortcuts.Library{Schema: shortcuts.SchemaV1}
	added, err := lib.HarvestCert("bootstrap/noether_selfcheck.noe", &scCert)
	if err != nil || added == 0 {
		fmt.Fprintf(os.Stderr, "[L3 FAIL] shortcuts harvest: added=%d err=%v\n", added, err)
		return 1
	}
	scEntry, hit := lib.Lookup(lib.Shortcuts[0].GoalNorm)
	if !hit || (scEntry.Status != kernel.StatusProved && scEntry.Status != kernel.StatusCertified) {
		fmt.Fprintf(os.Stderr, "[L3 FAIL] shortcuts lookup failed\n")
		return 1
	}
	fmt.Printf("[L3 PASS] Verified Shortcut Library harvested %d PROVED/CERTIFIED lemmas + verified cache hit\n", added)

	// L4: Real Linux Namespace-Isolated N-Worker Swarm
	swRep := swarm.RunSandboxed([]string{
		"bootstrap/noether_selfcheck.noe",
		"examples/02_sos_and_quintic_root.noe",
		"docs/wasm-demo/demo.noe",
	}, swarm.Options{Workers: 3, NoetherBin: selfBin})
	if swRep.PolicyDenied > 0 {
		// A host without the bwrap filesystem sandbox is REFUSED by the strict policy: report it as a
		// refusal (nothing ran, nothing is claimed), not as a verdict on the swarm itself.
		fmt.Fprintf(os.Stderr, "[L4 REFUSED] strict sandbox policy denied %d/%d swarm targets in isolation mode %q (needs bwrap filesystem+net+pid isolation); nothing ran and no isolation claim is made\n",
			swRep.PolicyDenied, swRep.TotalTargets, swRep.IsolationMode)
		return 1
	}
	if swRep.Refuted != 0 || swRep.Passed != 3 || !swRep.AllCleaned {
		fmt.Fprintf(os.Stderr, "[L4 FAIL] sandboxed swarm: %+v\n", swRep)
		return 1
	}
	if swRep.Policy == nil || !swRep.Policy.Enforced || swRep.Policy.SHA256 != sandbox.StrictPolicy().Digest() ||
		swRep.Policy.AllowUnsandboxedCommands || swRep.Policy.EnableWeakerNestedSandbox || swRep.Policy.NetworkAllowed {
		fmt.Fprintf(os.Stderr, "[L4 FAIL] swarm did not record/enforce the strict sandbox policy: %+v\n", swRep.Policy)
		return 1
	}
	fmt.Printf("[L4 PASS] 3-Worker Isolated Swarm (%s) verified %d/%d clean, all sandboxes cleaned; strict sandbox policy enforced (sha256=%s)\n",
		swRep.IsolationMode, swRep.Passed, swRep.TotalTargets, swRep.Policy.SHA256[:12])
	if msg, err := checkSwarmStrictPolicy(selfBin); err != nil {
		fmt.Fprintf(os.Stderr, "[L4 FAIL] swarm strict policy: %v\n", err)
		return 1
	} else {
		fmt.Printf("[L4 PASS] %s\n", msg)
	}
	fsMsg, fsOK := checkHostFSIsolation(tmpDir)
	if !fsOK {
		fmt.Fprintf(os.Stderr, "[L4 FAIL] %s\n", fsMsg)
		return 1
	}
	fmt.Printf("[L4 PASS] %s\n", fsMsg)

	// L5: Real Multi-Iteration Verifier-Gated RSI Engine (on temp copies)
	keplerCopy := filepath.Join(tmpDir, "kepler.noe")
	cleanCopy := filepath.Join(tmpDir, "selfcheck.noe")
	if kb, err := os.ReadFile("testdata/fail/01_unit_mismatch_kepler.noe"); err == nil {
		_ = os.WriteFile(keplerCopy, kb, 0o644)
	}
	if sb, err := os.ReadFile("bootstrap/noether_selfcheck.noe"); err == nil {
		_ = os.WriteFile(cleanCopy, sb, 0o644)
	}
	rsiLog := filepath.Join(tmpDir, "rsi-log.jsonl")
	rsiRes, err := rsi.RunEngine(rsi.RSIConfig{
		Targets:       []string{cleanCopy, keplerCopy},
		MaxIterations: 2,
		Workers:       2,
		LogPath:       rsiLog,
		NoetherBin:    selfBin,
	})
	if err != nil || rsiRes.Promoted < 1 || rsiRes.RolledBack != 0 || !rsiRes.Final.TCBVerified {
		fmt.Fprintf(os.Stderr, "[L5 FAIL] rsi engine: %+v err=%v\n", rsiRes, err)
		return 1
	}
	fmt.Printf("[L5 PASS] Verifier-Gated RSI promoted %d verified repair(s), 0 rollbacks, TCB verified\n", rsiRes.Promoted)

	// L6: Expanded .noe -> Go + WebAssembly Compilation (bootstrap + rich demo)
	for _, src := range []string{"bootstrap/noether_selfcheck.noe", "docs/wasm-demo/demo.noe"} {
		cg, err := codegen.EmitGo(src)
		if err != nil {
			fmt.Fprintf(os.Stderr, "[L6 FAIL] codegen %s: %v\n", src, err)
			return 1
		}
		wasmOut := filepath.Join(tmpDir, filepath.Base(src)+".wasm")
		if err := codegen.BuildWASM(cg.GoSource, wasmOut); err != nil {
			fmt.Fprintf(os.Stderr, "[L6 FAIL] wasm build %s: %v\n", src, err)
			return 1
		}
	}
	fmt.Printf("[L6 PASS] .noe -> Go + WebAssembly built cleanly for selfcheck + rich demo (status=%s)\n", kernel.StatusChecked)
	cgMsg, err := checkExpandedCodegen(selfBin, tmpDir)
	if err != nil {
		fmt.Fprintf(os.Stderr, "[L6 FAIL] expanded codegen gate: %v\n", err)
		return 1
	}
	fmt.Printf("[L6 PASS] %s\n", cgMsg)
	tvMsg, err := checkNumericAndImportTransval(selfBin, tmpDir)
	if err != nil {
		fmt.Fprintf(os.Stderr, "[L6 FAIL] numeric/import translation validation: %v\n", err)
		return 1
	}
	fmt.Printf("[L6 PASS] %s\n", tvMsg)

	// L7: Atomic Symbol Cell Mesh + Incremental Dirty/Reused Verification
	cm, err := cells.Analyze("bootstrap/noether_selfcheck.noe")
	if err != nil || cm.RefutedCells != 0 {
		fmt.Fprintf(os.Stderr, "[L7 FAIL] cells: %+v %v\n", cm, err)
		return 1
	}
	selfSrc, _ := os.ReadFile("bootstrap/noether_selfcheck.noe")
	inc, err := cells.AnalyzeIncremental(cm.Snapshot(), "bootstrap/noether_selfcheck.noe", append([]byte("// comment only\n"), selfSrc...))
	if err != nil || inc.RefutedCells != 0 || len(inc.DirtyCells) != 0 {
		fmt.Fprintf(os.Stderr, "[L7 FAIL] incremental cells: dirty=%d err=%v\n", len(inc.DirtyCells), err)
		return 1
	}
	fmt.Printf("[L7 PASS] Incremental Symbol Mesh verified %d cells, 0 dirty on comment edit, 0 refuted (overall=%s)\n", cm.TotalCells, cm.OverallStatus)

	// L8: Self-Aware Multi-Class Sandbox Auto-Repair + Soundness Guard
	rr, err := repair.Attempt("testdata/fail/01_unit_mismatch_kepler.noe")
	if err != nil || !rr.Repaired {
		fmt.Fprintf(os.Stderr, "[L8 FAIL] repair Kepler: %+v %v\n", rr, err)
		return 1
	}
	falseAssert := filepath.Join(tmpDir, "false_assert.noe")
	_ = os.WriteFile(falseAssert, []byte("assert(1 == 2)\n"), 0o644)
	guardRes, _ := repair.Attempt(falseAssert)
	if guardRes.Repaired {
		fmt.Fprintf(os.Stderr, "[L8 FAIL] soundness guard weakened a false assert!\n")
		return 1
	}
	// L8 seal: every candidate program runs inside the swarm's bwrap minimal-rootfs sandbox, repair
	// fails closed without it, and host-escape fixtures are refused (not "repaired", not called clean).
	sealMode, serr := repair.SealStatus()
	if serr != nil {
		fmt.Fprintf(os.Stderr, "[L8 FAIL] repair cannot run sealed: %v\n", serr)
		return 1
	}
	if !rr.Sealed || rr.SandboxMode != string(sealMode) {
		fmt.Fprintf(os.Stderr, "[L8 FAIL] Kepler repair was not sealed (sealed=%v mode=%q want %q)\n", rr.Sealed, rr.SandboxMode, sealMode)
		return 1
	}
	if _, ferr := repair.AttemptWith("testdata/fail/01_unit_mismatch_kepler.noe", repair.Options{SandboxMode: swarm.ModeTempdirFallback}); ferr == nil {
		fmt.Fprintf(os.Stderr, "[L8 FAIL] repair did NOT fail closed when the bwrap filesystem sandbox is unavailable\n")
		return 1
	} else if _, ok := ferr.(*repair.SealError); !ok {
		fmt.Fprintf(os.Stderr, "[L8 FAIL] fail-closed error has the wrong type: %v\n", ferr)
		return 1
	}
	const hostLeak = "/tmp/noether-should-never-exist.svg"
	leakBefore, leakBeforeErr := os.Stat(hostLeak)
	leakFixture := filepath.Join(tmpDir, "escape_leak.noe")
	leakPath := filepath.Join(tmpDir, "host-leak.svg")
	_ = os.WriteFile(leakFixture, []byte("plot_svg(\""+leakPath+"\", \"<svg/>\")\n"), 0o644)
	for _, fx := range []string{"testdata/fail/14_sandbox_escape_plot_svg.noe", "testdata/fail/14b_sandbox_escape_import.noe", leakFixture} {
		er, eerr := repair.Attempt(fx)
		if eerr != nil || er.Repaired || er.Applied || er.PatchedSource != "" || er.Verdict != repair.VerdictUnrepairable ||
			er.Refusal != "escape" || er.AfterStatus != kernel.StatusRefuted || len(er.Escape) == 0 {
			fmt.Fprintf(os.Stderr, "[L8 FAIL] escape fixture %s was not refused as UNREPAIRABLE/REFUTED: %+v err=%v\n", fx, er, eerr)
			return 1
		}
	}
	if _, serr := os.Stat(leakPath); serr == nil {
		fmt.Fprintf(os.Stderr, "[L8 FAIL] escape fixture wrote %s on the host\n", leakPath)
		return 1
	}
	if st, e2 := os.Stat(hostLeak); e2 == nil && (leakBeforeErr != nil || !st.ModTime().Equal(leakBefore.ModTime())) {
		fmt.Fprintf(os.Stderr, "[L8 FAIL] escape fixture created/modified %s on the host\n", hostLeak)
		return 1
	}
	for _, fx := range []string{"testdata/fail/03_silent_float_to_rat.noe", "testdata/fail/13_pde_cfl_violation.noe"} {
		fr, ferr := repair.Attempt(fx)
		if ferr != nil || !fr.Repaired || !fr.Sealed || !fr.GuardOK {
			fmt.Fprintf(os.Stderr, "[L8 FAIL] sealed numeric repair of %s: %+v err=%v\n", fx, fr, ferr)
			return 1
		}
	}
	fmt.Printf("[L8 PASS] Sealed Auto-Repair (mode=%s, fail-closed) fixed Kepler (%s -> %s), Float->Rat/Interval and FTCS CFL; refused 3 escape fixtures (UNREPAIRABLE/REFUTED, no host file); Soundness Guard refused false assert\n", sealMode, rr.BeforeStatus, rr.AfterStatus)
	l8Lines, err := checkRepairGate(selfBin, tmpDir)
	for _, l := range l8Lines {
		fmt.Println(l)
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "[L8 FAIL] %v\n", err)
		return 1
	}

	// L9: Honest Effect Boundaries (pure theorems + io script)
	effRep, err := effects.Audit("bootstrap/noether_selfcheck.noe")
	if err != nil || effRep.Status == kernel.StatusRefuted {
		fmt.Fprintf(os.Stderr, "[L9 FAIL] effects audit: %+v %v\n", effRep, err)
		return 1
	}
	fmt.Printf("[L9 PASS] Effect Boundary Audit passed (pure theorems verified, file_effects=%v)\n", effRep.FileEffects)

	// L10: Batch Translation Validation + Offline Proof-Carrying Package + Selfcheck Cert
	batchRep, err := transval.ValidateBatch(selfBin, []string{"bootstrap/noether_selfcheck.noe", "docs/wasm-demo/demo.noe"}, tmpDir)
	if err != nil || batchRep.OverallStatus != kernel.StatusChecked || batchRep.Checked != 2 {
		fmt.Fprintf(os.Stderr, "[L10 FAIL] transval batch: %+v %v\n", batchRep, err)
		return 1
	}
	tvPkg := filepath.Join(tmpDir, "selfcheck.tv.pkg.json")
	tvRep, err := transval.Validate(selfBin, "bootstrap/noether_selfcheck.noe", tvPkg)
	if err != nil || !tvRep.Equivalent {
		fmt.Fprintf(os.Stderr, "[L10 FAIL] transval pkg: %v\n", err)
		return 1
	}
	loadedPkg, err := pkgcert.ReadJSON(tvPkg)
	if err != nil || pkgcert.Verify(loadedPkg) != nil {
		fmt.Fprintf(os.Stderr, "[L10 FAIL] pkgcert verify failed\n")
		return 1
	}
	envVerdict := envelope.Verify(&envelope.Envelope{
		Schema: envelope.SchemaV1, Origin: "bootstrap-selfcheck", Kind: "cert", Cert: &scCert,
	})
	if !envVerdict.Valid {
		fmt.Fprintf(os.Stderr, "[L10 FAIL] bootstrap cert envelope invalid: %+v\n", envVerdict)
		return 1
	}
	fmt.Printf("[L10 PASS] Batch Translation Validation (2/2 CHECKED) + Offline Proof-Carrying Package + Selfcheck Cert (%s)\n",
		envVerdict.VerifiedStatus)

	// L10 (dual verifier): Go bin/noether-verify and the independent Python 3 verifier, run as
	// separate processes. Agreement is claimed only when both return the same definitive verdict.
	goVerify := findVerifierBin(selfBin)
	pyVerify := filepath.Join("tools", "verify_py", "noether_verify.py")
	ccLines, err := runCrossChecks(selfBin, goVerify, pyVerify, tmpDir, certPath, tvPkg)
	if err != nil {
		fmt.Fprintf(os.Stderr, "[L10 FAIL] dual-verifier cross-check: %v\n", err)
		return 1
	}
	for _, l := range ccLines {
		fmt.Println(l)
	}

	// L10 (self-hosting): the .noe mini-compiler is run by the interpreter (Stage-0), compiled to a
	// native binary by internal/codegen (Stage-1), and both must emit identical Go (fixed point).
	shRes, err := selfhost.RunBootstrapCheck(selfBin, "bootstrap/selfhost_compiler.noe")
	if err != nil || shRes == nil || shRes.Status != kernel.StatusChecked || !shRes.FixedPoint || !shRes.GoBytesEqual || !shRes.Stage2Matches {
		fmt.Fprintf(os.Stderr, "[L10 FAIL] self-host bootstrap: %+v err=%v\n", shRes, err)
		return 1
	}
	fmt.Printf("[L10 PASS] Self-Hosting .noe Compiler Bootstrap (status=%s): Stage-0 == Stage-1 emitted Go (fixed point, sha256=%s), Stage-2 output matches the independent reference interpreter (core-subset only, not full-language self-hosting)\n",
		shRes.Status, shRes.EmittedSHA256[:12])

	// L10 (genuine self-hosting): selfhost_v2.noe compiles its OWN full source; Stage-2 and Stage-3 Go are
	// byte-identical. Covers only the language subset that selfhost_v2.noe implements, so CHECKED, never PROVED.
	v2Res, err := selfhost.RunSelfCompileFixedPoint(selfBin, "bootstrap/selfhost_v2.noe")
	if err != nil || v2Res == nil || v2Res.Status != kernel.StatusChecked || !v2Res.Stage2EqStage3 || !v2Res.Stage3DemoEqStage0 || !v2Res.DemoOutputMatches {
		fmt.Fprintf(os.Stderr, "[L10 FAIL] selfhost_v2 fixed point: %+v err=%v\n", v2Res, err)
		return 1
	}
	fmt.Printf("[L10 PASS] Self-Compiling .noe Compiler selfhost_v2 (status=%s): compiled its own full source; Stage-2 Go == Stage-3 Go byte-for-byte (sha256=%s, %d bytes), Stage-3 demo Go == Stage-0 interpreter Go, demo output matches. Covers only the selfhost_v2 language subset; NOT full-language self-hosting\n",
		v2Res.Status, v2Res.Stage2GoSHA256[:12], v2Res.Stage2GoBytes)

	// L10 (Rattle bridge, outside the TCB): .noe contracts -> Rattle source. Never above CHECKED.
	rbMsg, err := checkRattleBridge(tmpDir)
	if err != nil {
		fmt.Fprintf(os.Stderr, "[L10 FAIL] rattle bridge: %v\n", err)
		return 1
	}
	fmt.Printf("[L10 PASS] %s\n", rbMsg)

	// L10 (registry): signed Ed25519 publish -> VerifyAll -> install round-trip, with the standalone
	// verifier as a mandatory admission gate and wrong-key / tampered-blob rejection controls.
	regMsg, err := checkRegistryRoundTrip(goVerify, tmpDir, loadedPkg)
	if err != nil {
		fmt.Fprintf(os.Stderr, "[L10 FAIL] registry: %v\n", err)
		return 1
	}
	fmt.Printf("[L10 PASS] %s\n", regMsg)
	arMsg, err := checkRegistryAntiRollback(goVerify, tmpDir, loadedPkg)
	if err != nil {
		fmt.Fprintf(os.Stderr, "[L10 FAIL] registry anti-rollback: %v\n", err)
		return 1
	}
	fmt.Printf("[L10 PASS] %s\n", arMsg)
	fmt.Println(trustedBaseStatement)
	fmt.Println("=== ALL 10 LEVELS PASSED ===")
	return 0
}

// findVerifierBin locates the standalone minimal-TCB verifier next to the running noether binary,
// then in ./bin.
func findVerifierBin(selfBin string) string {
	for _, c := range []string{filepath.Join(filepath.Dir(selfBin), "noether-verify"), filepath.Join("bin", "noether-verify")} {
		if st, err := os.Stat(c); err == nil && !st.IsDir() {
			return c
		}
	}
	return filepath.Join("bin", "noether-verify")
}

// checkHostFSIsolation proves, by really running a process in the swarm sandbox, that host files
// are not visible inside it. It prints the exact detected isolation mode and only claims the
// filesystem property for the bwrap minimal-rootfs modes.
func checkHostFSIsolation(tmpDir string) (string, bool) {
	mode := swarm.DetectIsolationMode()
	if !mode.IsBwrapFS() {
		return fmt.Sprintf("isolation mode is %q (NOT the bwrap minimal-rootfs mode %q): host filesystem isolation is NOT claimed",
			mode, swarm.ModeBwrapFSNetPidPrlimit), mode != swarm.ModeTempdirFallback
	}
	canary := filepath.Join(tmpDir, "host-canary.txt")
	_ = os.WriteFile(canary, []byte("host secret"), 0o600)
	abs, _ := filepath.Abs("go.mod")
	probes := []string{canary, abs, "/etc/passwd", "/home", "/workspace", "/root", "/var", os.Getenv("HOME")}
	script := "for f in \"$@\"; do if [ -n \"$f\" ] && [ -e \"$f\" ]; then echo \"LEAK:$f\"; fi; done; echo probe-done"
	res := swarm.RunInSandbox(swarm.SandboxSpec{
		Argv:    append([]string{"/bin/sh", "-c", script, "sh"}, probes...),
		Timeout: 30 * time.Second,
	})
	if res.Error != "" || res.ExitCode != 0 || !strings.Contains(res.Stdout, "probe-done") {
		return fmt.Sprintf("sandbox probe did not run cleanly: mode=%s exit=%d err=%q stderr=%q", res.IsolationMode, res.ExitCode, res.Error, res.Stderr), false
	}
	if strings.Contains(res.Stdout, "LEAK:") {
		return fmt.Sprintf("HOST FILESYSTEM LEAK inside sandbox (%s): %s", res.IsolationMode, strings.TrimSpace(res.Stdout)), false
	}
	if !res.SandboxCleaned {
		return "sandbox workdir was not cleaned", false
	}
	return fmt.Sprintf("host filesystem isolation holds (mode=%s): %d host probe paths (canary file, repo go.mod, /etc/passwd, /home, /workspace, /root, /var, $HOME) invisible inside the sandbox", res.IsolationMode, len(probes)), true
}

// checkNumericAndImportTransval translation-validates exact Rat / Complex / Qty programs and a
// multi-module program with local imports (interpreter vs compiled Go binary). Results are CHECKED
// (bounded differential testing), never PROVED.
func checkNumericAndImportTransval(selfBin, tmpDir string) (string, error) {
	dir := filepath.Join(tmpDir, "numeric-tv")
	if err := os.MkdirAll(filepath.Join(dir, "lib"), 0o755); err != nil {
		return "", err
	}
	put := func(name, src string) (string, error) {
		p := filepath.Join(dir, name)
		return p, os.WriteFile(p, []byte(src), 0o644)
	}
	var files []string
	for _, f := range [][2]string{
		{"rat.noe", "let a = 1/3\nprintln(a, a + 1/6, 7 / 2, (2/3) ^ 3, floor(7/2))\nassert_eq(a * 3, 1)\n"},
		{"cx.noe", "let z = complex(1, 2)\nprintln(z * z, z / complex(3, 4), c_abs2(z))\n"},
		{"qty.noe", "let d = 3 [km]\nlet t = 2 [hr]\nprintln(d / t, d + 500 [m], (d to [m]))\nassert_eq(1 [km], 1000 [m])\n"},
	} {
		p, err := put(f[0], f[1])
		if err != nil {
			return "", err
		}
		files = append(files, p)
	}
	br, err := transval.ValidateBatch(selfBin, files, filepath.Join(dir, "pkgs"))
	if err != nil || br.OverallStatus != kernel.StatusChecked || br.Checked != 3 {
		return "", fmt.Errorf("Rat/Complex/Qty batch: %+v err=%v", br, err)
	}
	for _, r := range br.Reports {
		if !r.Equivalent || r.VerifiedStatus != kernel.StatusChecked || r.RefOutput == "" || r.RefOutput != r.CompiledOutput {
			return "", fmt.Errorf("%s not equivalent/CHECKED: %+v", r.File, r)
		}
	}
	if _, err := put("lib/ratlib.noe", "pub fn third(x: Rat) -> Rat { x / 3 }\nprintln(\"ratlib loaded\")\n"); err != nil {
		return "", err
	}
	if _, err := put("mid.noe", "import \"lib/ratlib\"\npub fn sixth(x: Rat) -> Rat { third(x) / 2 }\n"); err != nil {
		return "", err
	}
	mainP, err := put("main.noe", "import \"lib/ratlib\"\nimport mid\nprintln(third(1), sixth(1), third(sixth(2)))\n")
	if err != nil {
		return "", err
	}
	imp, err := transval.Validate(selfBin, mainP, filepath.Join(dir, "main.pkg.json"))
	if err != nil || !imp.Equivalent || imp.VerifiedStatus != kernel.StatusChecked || len(imp.Modules) != 3 {
		return "", fmt.Errorf("multi-file import program: %+v err=%v", imp, err)
	}
	if pkg, err := pkgcert.ReadJSON(imp.PackagePath); err != nil || pkgcert.Verify(pkg) != nil {
		return "", fmt.Errorf("import package does not verify: %v", err)
	}
	return fmt.Sprintf("Rat/Complex/Qty (3/3) + local-import multi-module program (%d modules) translation-validated interpreter == compiled Go (status=%s, never PROVED)",
		len(imp.Modules), kernel.StatusChecked), nil
}

// runCrossChecks drives internal/crosscheck over real artifacts: valid ones must be AGREED_VALID,
// tampered ones AGREED_INVALID, and a cert using rules the Python verifier lacks must be reported
// as PARTIAL_UNSUPPORTED (Go verdict only), never as agreement.
func runCrossChecks(selfBin, goVerify, pyVerify, tmpDir, certPath, pkgPath string) ([]string, error) {
	if _, err := exec.LookPath(crosscheck.PythonBin); err != nil {
		return nil, fmt.Errorf("%s not found: the independent Python verifier cannot run (gate requires it)", crosscheck.PythonBin)
	}
	var out []string
	nAgreed := 0 // artifacts on which BOTH verifiers returned the same definitive verdict
	want := func(r crosscheck.Report, err error, status string) error {
		if err != nil || r.Status != status {
			return fmt.Errorf("%s: want %s, got err=%v %s", r.Kind, status, err, r)
		}
		if r.Agreed {
			nAgreed++
		}
		return nil
	}
	// DRAT: committed real proof, then a forged proof.
	cnf := "discoveries/proofs/track_c/wr2_shift_0_n9.cnf"
	drat := "discoveries/proofs/track_c/wr2_shift_0_n9.drat"
	r, err := crosscheck.CrossCheckDRAT(goVerify, pyVerify, cnf, drat)
	if e := want(r, err, crosscheck.StatusAgreedValid); e != nil {
		return nil, e
	}
	forged := filepath.Join(tmpDir, "forged.drat")
	_ = os.WriteFile(forged, []byte("0\n"), 0o644)
	rf, err := crosscheck.CrossCheckDRAT(goVerify, pyVerify, cnf, forged)
	if e := want(rf, err, crosscheck.StatusAgreedInvalid); e != nil {
		return nil, e
	}
	out = append(out, fmt.Sprintf("[L10 PASS] Dual-Verifier DRAT: real proof AGREED_VALID (go=%d py=%d), forged empty-clause proof AGREED_INVALID (go=%d py=%d)",
		r.Go.Exit, r.Python.Exit, rf.Go.Exit, rf.Python.Exit))

	// cert/v1: real selfcheck cert (PROVED), then a corrupted digest.
	rc, err := crosscheck.CrossCheckCert(goVerify, pyVerify, certPath)
	if e := want(rc, err, crosscheck.StatusAgreedValid); e != nil {
		return nil, e
	}
	raw, err := os.ReadFile(certPath)
	if err != nil {
		return nil, err
	}
	var kc kernel.Cert
	if err := json.Unmarshal(raw, &kc); err != nil || kc.KernelDigestSHA256 == "" {
		return nil, fmt.Errorf("cannot parse selfcheck cert: %v", err)
	}
	badDigest := strings.Repeat("0", 64)
	if kc.KernelDigestSHA256 == badDigest {
		badDigest = strings.Repeat("1", 64)
	}
	tamperedCert := filepath.Join(tmpDir, "tampered.cert.json")
	_ = os.WriteFile(tamperedCert, []byte(strings.Replace(string(raw), kc.KernelDigestSHA256, badDigest, 1)), 0o644)
	rt, err := crosscheck.CrossCheckCert(goVerify, pyVerify, tamperedCert)
	if e := want(rt, err, crosscheck.StatusAgreedInvalid); e != nil {
		return nil, e
	}
	out = append(out, fmt.Sprintf("[L10 PASS] Dual-Verifier cert/v1: selfcheck cert (%s) AGREED_VALID, corrupted-digest cert AGREED_INVALID", kc.OverallStatus))

	// noether.pkg/v1: sealed translation-validation package (CHECKED), then a source-tampered copy.
	rp, err := crosscheck.CrossCheckPkg(goVerify, pyVerify, pkgPath)
	if e := want(rp, err, crosscheck.StatusAgreedValid); e != nil {
		return nil, e
	}
	pb, err := os.ReadFile(pkgPath)
	if err != nil {
		return nil, err
	}
	tamperedPkg := filepath.Join(tmpDir, "tampered.pkg.json")
	_ = os.WriteFile(tamperedPkg, []byte(strings.Replace(string(pb), "\"source\": \"", "\"source\": \"// tampered\\n", 1)), 0o644)
	rpt, err := crosscheck.CrossCheckPkg(goVerify, pyVerify, tamperedPkg)
	if e := want(rpt, err, crosscheck.StatusAgreedInvalid); e != nil {
		return nil, e
	}
	out = append(out, fmt.Sprintf("[L10 PASS] Dual-Verifier noether.pkg/v1: sealed package (%s) AGREED_VALID, source-tampered package AGREED_INVALID (Go side = package structure checks + noether-verify --cert; noether-verify has no --pkg mode)", pkgStatus(pb)))

	// Real certificates from the shipped examples (cert/v1 and cert/v2). Rules:
	//   AGREED_VALID  = both verifiers independently accepted it ("independently re-checked");
	//   PARTIAL_UNSUPPORTED = Go checked, Python ABSTAINED; allowed only for allowlisted rules and NEVER
	//                   counted as an agreement; DISAGREEMENT / ERROR always fail the gate.
	allow, err := loadUnsupportedAllowlist(filepath.Join("tools", "verify_py", "unsupported_allowlist.txt"))
	if err != nil {
		return nil, err
	}
	type exCase struct {
		ex      string
		schema  string
		want    string   // AGREED_VALID or PARTIAL_UNSUPPORTED
		abstain []string // rules the Python verifier must name when it abstains
	}
	cases := []exCase{
		{"examples/02_sos_and_quintic_root.noe", "cert/v1", crosscheck.StatusAgreedValid, nil},
		{"examples/08_grobner_geometry_proof.noe", "cert/v2", crosscheck.StatusAgreedValid, nil},
		{"examples/11_navier_stokes_2d_vortex.noe", "cert/v2", crosscheck.StatusAgreedValid, nil},
		{"examples/10_quantum_schrodinger_unitarity.noe", "cert/v2", crosscheck.StatusPartialUnsupported, []string{"QuantumCert"}},
		{"examples/12_variational_revad_brachistochrone.noe", "cert/v2", crosscheck.StatusPartialUnsupported, []string{"OdeEnclosure"}},
		{"examples/13_bmc_protocol_and_lia_synth.noe", "cert/v2", crosscheck.StatusPartialUnsupported, []string{"SmtUnsat"}},
	}
	nPartial := 0
	var partialNames []string
	for _, c := range cases {
		cp := filepath.Join(tmpDir, strings.TrimSuffix(filepath.Base(c.ex), ".noe")+".cert.json")
		// The run's own exit code is not the artifact: the certificate is, and both verifiers judge it.
		_, _ = exec.Command(selfBin, "run", "--cert="+cp, c.ex).CombinedOutput()
		if _, serr := os.Stat(cp); serr != nil {
			return nil, fmt.Errorf("%s produced no certificate", c.ex)
		}
		if b, _ := os.ReadFile(cp); !strings.Contains(string(b), "\"schema\": \""+c.schema+"\"") && !strings.Contains(string(b), "\"schema\":\""+c.schema+"\"") {
			return nil, fmt.Errorf("%s: expected a %s certificate", c.ex, c.schema)
		}
		rep, err := crosscheck.CrossCheckCert(goVerify, pyVerify, cp)
		if err != nil || rep.Disagreement || rep.Status == crosscheck.StatusError || rep.Status == crosscheck.StatusDisagreement {
			return nil, fmt.Errorf("%s: DISAGREEMENT/ERROR is never tolerated: err=%v %s", c.ex, err, rep)
		}
		if rep.Status != c.want {
			return nil, fmt.Errorf("%s: want %s, got %s", c.ex, c.want, rep)
		}
		switch rep.Status {
		case crosscheck.StatusAgreedValid:
			if !rep.BothValid() {
				return nil, fmt.Errorf("%s: AGREED_VALID without two VALID exits: %s", c.ex, rep)
			}
			nAgreed++
		case crosscheck.StatusPartialUnsupported:
			if rep.Agreed || rep.Python.Exit != 3 || rep.Go.Exit != 0 {
				return nil, fmt.Errorf("%s: PARTIAL_UNSUPPORTED must be Go VALID + Python exit 3 and never an agreement: %s", c.ex, rep)
			}
			rules, err := pythonUnsupportedRules(pyVerify, cp)
			if err != nil {
				return nil, fmt.Errorf("%s: %v", c.ex, err)
			}
			for _, r := range rules {
				if !allow[r] {
					return nil, fmt.Errorf("%s: Python abstains on %q which is NOT in tools/verify_py/unsupported_allowlist.txt (new unlisted unsupported rule fails the gate)", c.ex, r)
				}
			}
			for _, want := range c.abstain {
				found := false
				for _, r := range rules {
					found = found || r == want
				}
				if !found {
					return nil, fmt.Errorf("%s: expected Python to name abstained rule %s, got %v", c.ex, want, rules)
				}
			}
			nPartial++
			partialNames = append(partialNames, fmt.Sprintf("%s[%s]", filepath.Base(c.ex), strings.Join(rules, ",")))
		}
		// negative control: a corrupted digest must be rejected by BOTH verifiers, also on abstained certs
		raw, _ := os.ReadFile(cp)
		var kcc kernel.Cert
		if err := json.Unmarshal(raw, &kcc); err != nil || kcc.KernelDigestSHA256 == "" {
			return nil, fmt.Errorf("%s: cannot parse certificate: %v", c.ex, err)
		}
		bad := filepath.Join(tmpDir, "bad-"+filepath.Base(cp))
		_ = os.WriteFile(bad, []byte(strings.Replace(string(raw), kcc.KernelDigestSHA256, strings.Repeat("0", 64), 1)), 0o644)
		rb, err := crosscheck.CrossCheckCert(goVerify, pyVerify, bad)
		if e := want(rb, err, crosscheck.StatusAgreedInvalid); e != nil {
			return nil, e
		}
	}
	out = append(out, fmt.Sprintf("[L10 PASS] Dual-Verifier rule coverage (examples, cert/v1+cert/v2, each also re-run with a corrupted digest -> AGREED_INVALID): %d AGREED (independently re-checked by both verifiers, valid + tampered-invalid controls, DRAT/cert/pkg included), %d PARTIAL_UNSUPPORTED = Go-checked only, Python ABSTAINED, NOT counted as agreement: %s",
		nAgreed, nPartial, strings.Join(partialNames, " ")))
	out = append(out, "[L10 INFO] Python abstains (never VALID) on: "+strings.Join(sortedKeys(allow), ", ")+
		" (allowlist tools/verify_py/unsupported_allowlist.txt; a new unlisted abstention fails the gate). Everything else in the rule table is re-implemented with exact rationals in Python.")
	return out, nil
}

// loadUnsupportedAllowlist reads one rule name per line ('#' comments and blank lines ignored).
func loadUnsupportedAllowlist(path string) (map[string]bool, error) {
	b, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("unsupported-rule allowlist: %w", err)
	}
	m := map[string]bool{}
	for _, l := range strings.Split(string(b), "\n") {
		if i := strings.Index(l, "#"); i >= 0 {
			l = l[:i]
		}
		if l = strings.TrimSpace(l); l != "" {
			m[l] = true
		}
	}
	if len(m) == 0 {
		return nil, fmt.Errorf("unsupported-rule allowlist %s is empty", path)
	}
	return m, nil
}

func sortedKeys(m map[string]bool) []string {
	var ks []string
	for k := range m {
		ks = append(ks, k)
	}
	sort.Strings(ks)
	return ks
}

// pythonUnsupportedRules asks the Python verifier (--json) which rules it abstained on.
func pythonUnsupportedRules(pyVerify, certPath string) ([]string, error) {
	c := exec.Command(crosscheck.PythonBin, pyVerify, "--json", "--cert", certPath)
	c.Env = append(os.Environ(), "PYTHONDONTWRITEBYTECODE=1")
	outb, err := c.Output()
	var ee *exec.ExitError
	if err != nil && !(errors.As(err, &ee) && ee.ExitCode() == 3) {
		return nil, fmt.Errorf("python --json: %v", err)
	}
	var rep struct {
		Valid bool     `json:"valid"`
		Rules []string `json:"unsupported_rules"`
	}
	if err := json.Unmarshal(outb, &rep); err != nil {
		return nil, fmt.Errorf("python --json output: %v", err)
	}
	if rep.Valid || len(rep.Rules) == 0 {
		return nil, fmt.Errorf("python abstention without named rules (valid=%v)", rep.Valid)
	}
	return rep.Rules, nil
}

func pkgStatus(raw []byte) string {
	var p struct {
		S string `json:"overall_status"`
	}
	_ = json.Unmarshal(raw, &p)
	return p.S
}

// checkRegistryRoundTrip publishes a verified package to a fresh signed registry, audits it with
// VerifyAll, installs it back, and checks that a wrong key and a tampered blob are rejected.
func checkRegistryRoundTrip(goVerify, tmpDir string, pkg *pkgcert.Package) (string, error) {
	regDir := filepath.Join(tmpDir, "registry")
	reg, err := registry.Open(regDir, registry.WithVerifier(goVerify), registry.RequireExternalVerifier())
	if err != nil {
		return "", err
	}
	pub, priv, err := registry.GenerateKeypair()
	if err != nil {
		return "", err
	}
	entry, err := reg.Publish(pkg, priv)
	if err != nil {
		return "", fmt.Errorf("publish: %w", err)
	}
	rep, err := reg.VerifyAll(pub)
	if err != nil || rep == nil || len(rep.Entries) != 1 || !rep.Entries[0].OK || len(rep.Orphans) != 0 {
		return "", fmt.Errorf("VerifyAll: %+v err=%v", rep, err)
	}
	got, err := reg.Install(entry.Name, entry.Version, pub)
	if err != nil || pkgcert.Verify(got) != nil || got.SourceSHA256 != pkg.SourceSHA256 || got.OverallStatus != pkg.OverallStatus {
		return "", fmt.Errorf("install round-trip: %v", err)
	}
	otherPub, _, err := registry.GenerateKeypair()
	if err != nil {
		return "", err
	}
	if _, err := reg.Install(entry.Name, entry.Version, otherPub); err == nil {
		return "", fmt.Errorf("install with the WRONG public key was accepted")
	}
	blob := filepath.Join(regDir, "blobs", entry.Digest+".pkg.json")
	b, err := os.ReadFile(blob)
	if err != nil {
		return "", err
	}
	if err := os.WriteFile(blob, append(b, ' '), 0o644); err != nil {
		return "", err
	}
	if _, err := reg.Install(entry.Name, entry.Version, pub); err == nil {
		return "", fmt.Errorf("install of a TAMPERED blob was accepted")
	}
	if _, err := reg.VerifyAll(pub); err == nil {
		return "", fmt.Errorf("VerifyAll accepted a tampered blob")
	}
	return fmt.Sprintf("Registry Ed25519 round-trip: Publish(%s@%s, status=%s, key_id=%s) -> VerifyAll 1/1 OK, 0 orphans -> Install verified; wrong key and tampered blob both REJECTED (external verifier %s gates admission)",
		entry.Name, entry.Version, entry.Status, entry.KeyID, filepath.Base(reg.Verifier())), nil
}

// ---------------------------------------------------------------------------
// Gates added for the L4 / L6 / L8 / L10 hardening work. Everything here is outside the minimal TCB
// (bin/noether-verify and its packages); ranks are never raised: codegen / self-host / repair
// suggestions stay CHECKED, the Rattle bridge stays UNKNOWN without a Rattle binary and is at most
// CHECKED with one, and a Python abstention (PARTIAL_UNSUPPORTED) is never an agreement.
// ---------------------------------------------------------------------------

const trustedBaseStatement = "[L10 INFO] Trusted base (explicit): Go toolchain with CGO_ENABLED=0; internal/kernel, internal/drat, internal/sat/rup, internal/num, internal/diag, cmd/noether-verify; " +
	"CPython 3 stdlib (fractions, hashlib, json); the registry pin file; the verifier public key supplied by the caller. NOT trusted: the compiler/evaluator that produced a cert, registry directory contents, index.json, " +
	"bin/noether itself, the repair engine, the Rattle bridge. Not covered: two verifiers agreeing excludes a shared bug only if the implementations differ; both follow one reading of the cert format, " +
	"and Python uses exact rational intervals where Go uses outward-rounded big.Float (a hairline IntervalBound could surface as DISAGREEMENT, which fails this gate)."

// gateMkTree writes rel->content below dir.
func gateMkTree(dir string, files map[string]string) error {
	for rel, c := range files {
		p := filepath.Join(dir, filepath.FromSlash(rel))
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			return err
		}
		if err := os.WriteFile(p, []byte(c), 0o644); err != nil {
			return err
		}
	}
	return nil
}

// runGoTests runs `go test` for the given packages and -run regex under CGO_ENABLED=0.
func runGoTests(pkgs []string, run string) error {
	args := append([]string{"test", "-count=1", "-run", run}, pkgs...)
	cmd := exec.Command("go", args...)
	cmd.Env = append(os.Environ(), "CGO_ENABLED=0", "NOETHER_LEDGER=off")
	out, err := cmd.CombinedOutput()
	if err != nil {
		return fmt.Errorf("go test -run %q %s failed: %v\n%s", run, strings.Join(pkgs, " "), err, tailString(string(out), 2500))
	}
	return nil
}

func tailString(s string, n int) string {
	if len(s) > n {
		return "..." + s[len(s)-n:]
	}
	return s
}

// checkSwarmStrictPolicy: every weaker isolation mode (and every loosened policy) is REFUSED as a
// whole: nothing runs, Passed == 0, denied targets are UNKNOWN with exit -1 (fail closed).
func checkSwarmStrictPolicy(selfBin string) (string, error) {
	targets := []string{"bootstrap/noether_selfcheck.noe", "docs/wasm-demo/demo.noe"}
	weaker := []swarm.IsolationMode{swarm.ModeUserNetPidPrlimit, swarm.ModeUserNetPid, swarm.ModeBwrapPrlimit, swarm.ModeBwrap, swarm.ModeTempdirFallback}
	for _, m := range weaker {
		rep := swarm.RunSandboxed(targets, swarm.Options{Workers: 2, NoetherBin: selfBin, ForceMode: m})
		if rep.PolicyDenied != len(targets) || rep.Passed != 0 || rep.Policy != nil || rep.Refuted != len(targets) {
			return "", fmt.Errorf("mode %s was not refused: denied=%d passed=%d refuted=%d policy=%v", m, rep.PolicyDenied, rep.Passed, rep.Refuted, rep.Policy)
		}
		for _, r := range rep.Results {
			if !r.PolicyDenied || r.Status != kernel.StatusUnknown || r.ExitCode != -1 || r.Error == "" || r.Passed {
				return "", fmt.Errorf("mode %s: denied target %s is not UNKNOWN/exit -1/with error: %+v", m, r.Target, r)
			}
		}
	}
	loose := sandbox.StrictPolicy()
	loose.AllowUnsandboxedCommands = true
	rep := swarm.RunSandboxed(targets, swarm.Options{Workers: 2, NoetherBin: selfBin, Policy: &loose})
	if rep.PolicyDenied != len(targets) || rep.Passed != 0 {
		return "", fmt.Errorf("a loosened policy was not refused as a whole: denied=%d passed=%d", rep.PolicyDenied, rep.Passed)
	}
	return fmt.Sprintf("Swarm is strict: %d weaker isolation modes and a loosened policy each REFUSED all %d targets (policy_denied=%d, passed=0, denied targets UNKNOWN exit -1; no weaker-box fallback)",
		len(weaker), len(targets), len(targets)), nil
}

// checkExpandedCodegen: native Go + WebAssembly (GOOS=js GOARCH=wasm, CGO_ENABLED=0) for the 8 programs
// the code generator supports, translation validation over them, and a repo-wide scan. CHECKED only.
func checkExpandedCodegen(selfBin, tmpDir string) (string, error) {
	eight := []string{
		"bootstrap/noether_selfcheck.noe",
		"bootstrap/selfhost_compiler.noe",
		"bootstrap/selfhost_v2.noe",
		"docs/wasm-demo/demo.noe",
		"testdata/pass/01_exact_and_units.noe",
		"testdata/pass/02_closures_and_tco.noe",
		"examples/01_collatz_sieve.noe",
		"examples/03_prime_cert_gaps.noe",
	}
	for _, src := range eight {
		cg, err := codegen.EmitGo(src)
		if err != nil {
			return "", fmt.Errorf("codegen %s: %w", src, err)
		}
		if err := codegen.BuildWASM(cg.GoSource, filepath.Join(tmpDir, strings.ReplaceAll(src, "/", "_")+".wasm")); err != nil {
			return "", fmt.Errorf("wasm build %s: %w", src, err)
		}
	}
	var scan []string
	for _, pat := range []string{"examples/*.noe", "bootstrap/*.noe", "docs/wasm-demo/*.noe", "testdata/pass/*.noe"} {
		m, err := filepath.Glob(pat)
		if err != nil {
			return "", err
		}
		scan = append(scan, m...)
	}
	sort.Strings(scan)
	br, err := transval.ValidateBatch(selfBin, scan, filepath.Join(tmpDir, "repo-scan"))
	if err != nil {
		return "", fmt.Errorf("repo scan: %w", err)
	}
	byFile := map[string]transval.Report{}
	for _, r := range br.Reports {
		byFile[filepath.ToSlash(r.File)] = r
		if r.VerifiedStatus == kernel.StatusRefuted {
			return "", fmt.Errorf("REFUTED (miscompilation) %s: %s", r.File, r.Detail)
		}
		if r.VerifiedStatus == kernel.StatusProved || r.VerifiedStatus == kernel.StatusCertified {
			return "", fmt.Errorf("bounded validation reported %s for %s (CHECKED is the ceiling)", r.VerifiedStatus, r.File)
		}
	}
	for _, src := range eight {
		r, ok := byFile[src]
		if !ok || r.VerifiedStatus != kernel.StatusChecked || !r.Equivalent {
			return "", fmt.Errorf("%s is not translation-validated CHECKED: %+v", src, r)
		}
	}
	if br.Refuted != 0 || br.Checked < 8 {
		return "", fmt.Errorf("repo scan: REFUTED=%d (want 0) CHECKED=%d (want >= 8)", br.Refuted, br.Checked)
	}
	return fmt.Sprintf("Expanded codegen: %d .noe files -> native Go + WebAssembly (GOOS=js GOARCH=wasm, CGO_ENABLED=0) and translation-validated; repo scan %d files: CHECKED=%d UNKNOWN=%d (outside the supported subset, reported, not hidden) REFUTED=%d; never PROVED (status=%s)",
		len(eight), br.Total, br.Checked, br.Unknown, br.Refuted, kernel.StatusChecked), nil
}

// checkRattleBridge translates a core .noe program with contracts to Rattle. Outside the TCB.
func checkRattleBridge(tmpDir string) (string, error) {
	src := "fn add_pos(a: Int, b: Int) -> Int\n  requires a >= 0 && b >= 0\n  ensures a + b >= a\n{\n  return a + b\n}\n\nprintln(add_pos(3, 4))\n"
	p := filepath.Join(tmpDir, "rattle_bridge_gate.noe")
	if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
		return "", err
	}
	res, err := rattlebridge.TranslateAndCheck(p)
	if err != nil {
		return "", fmt.Errorf("translation failed: %w", err)
	}
	if !res.HasContracts || !strings.Contains(res.RattleSource, "requires {") || !strings.Contains(res.RattleSource, "ensures") || strings.TrimSpace(res.BuildBazel) == "" {
		return "", fmt.Errorf("translation did not emit Rattle source with contracts + a Bazel scaffold: %+v", res)
	}
	if res.CheckerStatus == kernel.StatusProved || res.CheckerStatus == kernel.StatusCertified {
		return "", fmt.Errorf("the Rattle bridge reported %s: it may never exceed CHECKED", res.CheckerStatus)
	}
	bin := rattlebridge.FindRattleBinary()
	switch {
	case bin == "" && res.CheckerStatus != kernel.StatusUnknown:
		return "", fmt.Errorf("no Rattle binary exists but CheckerStatus=%s (must be UNKNOWN)", res.CheckerStatus)
	case bin != "" && res.CheckerStatus != kernel.StatusUnknown && res.CheckerStatus != kernel.StatusChecked:
		return "", fmt.Errorf("Rattle at %s returned %s for a translated contract program: %s", bin, res.CheckerStatus, res.CheckerNote)
	}
	if bin == "" {
		return fmt.Sprintf("Rattle bridge (outside TCB): .noe contracts translated to Rattle (+ Bazel scaffold, sha256=%s); no Rattle binary under external/rattle or tools/bin, so the checker status is %s (UNKNOWN / not checked, never PROVED)", res.RattleSHA256[:12], res.CheckerStatus), nil
	}
	return fmt.Sprintf("Rattle bridge (outside TCB): translated and checked by %s (status=%s; at most CHECKED, never Noether PROVED/CERTIFIED): %s", bin, res.CheckerStatus, res.CheckerNote), nil
}

// checkRegistryAntiRollback: signed monotonic sequence + local pin. Each scenario uses its own registry
// directory; the pin file lives OUTSIDE it (as in production: separate storage).
func checkRegistryAntiRollback(goVerify, tmpDir string, pkg *pkgcert.Package) (string, error) {
	pinDir := filepath.Join(tmpDir, "registry-pins")
	if err := os.MkdirAll(pinDir, 0o755); err != nil {
		return "", err
	}
	pub, priv, err := registry.GenerateKeypair()
	if err != nil {
		return "", err
	}
	fresh := func(name string) (*registry.Registry, error) {
		return registry.Open(filepath.Join(tmpDir, "reg-ar-"+name),
			registry.WithVerifier(goVerify), registry.RequireExternalVerifier(), registry.WithPinFile(filepath.Join(pinDir, name+".pin.json")))
	}
	publish2 := func(name string) (*registry.Registry, []byte, registry.Entry, error) {
		r, err := fresh(name)
		if err != nil {
			return nil, nil, registry.Entry{}, err
		}
		if _, err := r.PublishVersion(pkg, "1.0.0", priv); err != nil {
			return nil, nil, registry.Entry{}, fmt.Errorf("publish 1: %w", err)
		}
		old, err := os.ReadFile(filepath.Join(r.Dir(), "index.json"))
		if err != nil {
			return nil, nil, registry.Entry{}, err
		}
		e2, err := r.PublishVersion(pkg, "2.0.0", priv)
		if err != nil {
			return nil, nil, registry.Entry{}, fmt.Errorf("publish 2: %w", err)
		}
		return r, old, e2, nil
	}
	if filepath.Dir(pinDir) == "" {
		return "", fmt.Errorf("bad pin dir")
	}

	// 1. rollback to an older, genuinely signed index
	r, old, _, err := publish2("rollback")
	if err != nil {
		return "", err
	}
	rep, err := r.VerifyAll(pub)
	if err != nil || rep == nil {
		return "", fmt.Errorf("VerifyAll before rollback: %v", err)
	}
	pinned := rep.Seq
	if strings.HasPrefix(r.PinPath(), r.Dir()) {
		return "", fmt.Errorf("pin file %s is inside the registry directory", r.PinPath())
	}
	if err := os.WriteFile(filepath.Join(r.Dir(), "index.json"), old, 0o644); err != nil {
		return "", err
	}
	if _, err := r.VerifyAll(pub); !errors.Is(err, registry.ErrRollback) {
		return "", fmt.Errorf("restored older index: want ErrRollback, got %v", err)
	}

	// 2. an entry removed from the index (head kept) and 3. a deleted blob
	r2, _, _, err := publish2("deleted-entry")
	if err != nil {
		return "", err
	}
	if _, err := r2.VerifyAll(pub); err != nil {
		return "", err
	}
	raw, _ := os.ReadFile(filepath.Join(r2.Dir(), "index.json"))
	var m map[string]any
	if err := json.Unmarshal(raw, &m); err != nil {
		return "", err
	}
	ents, _ := m["entries"].([]any)
	if len(ents) != 2 {
		return "", fmt.Errorf("expected 2 index entries, got %d", len(ents))
	}
	m["entries"] = ents[:1]
	nb, _ := json.MarshalIndent(m, "", "  ")
	if err := os.WriteFile(filepath.Join(r2.Dir(), "index.json"), nb, 0o644); err != nil {
		return "", err
	}
	if _, err := r2.VerifyAll(pub); !errors.Is(err, registry.ErrDeleted) {
		return "", fmt.Errorf("entry removed from index: want ErrDeleted, got %v", err)
	}
	r3, _, e2, err := publish2("deleted-blob")
	if err != nil {
		return "", err
	}
	if err := os.Remove(filepath.Join(r3.Dir(), "blobs", e2.Digest+".pkg.json")); err != nil {
		return "", err
	}
	if _, err := r3.VerifyAll(pub); !errors.Is(err, registry.ErrDeleted) {
		return "", fmt.Errorf("deleted blob: want ErrDeleted, got %v", err)
	}

	// 4. key revocation
	r4, _, _, err := publish2("revoked")
	if err != nil {
		return "", err
	}
	if err := r4.Revoke(registry.KeyID(pub), "gate: simulated key compromise"); err != nil {
		return "", err
	}
	if _, err := r4.Install("", "1.0.0", pub); !errors.Is(err, registry.ErrKeyRevoked) {
		return "", fmt.Errorf("revoked key: want ErrKeyRevoked on Install, got %v", err)
	}
	return fmt.Sprintf("Registry anti-rollback (signed monotonic sequence + local pin, pin file outside the registry dir; pinned sequence=%d): restored older signed index -> ErrRollback; entry removed from index -> ErrDeleted; blob deleted -> ErrDeleted; revoked signing key -> ErrKeyRevoked on Install", pinned), nil
}

// checkRepairGate runs the L8 repair/sandbox checks. It returns the PASS lines it earned (also on error).
func checkRepairGate(selfBin, tmpDir string) ([]string, error) {
	var out []string
	add := func(format string, a ...any) { out = append(out, "[L8 PASS] "+fmt.Sprintf(format, a...)) }

	msg, err := checkRepairSubdirImports(selfBin, tmpDir)
	if err != nil {
		return out, fmt.Errorf("sub-directory imports: %w", err)
	}
	add("%s", msg)
	if msg, err = checkRepairCFLAgreement(selfBin); err != nil {
		return out, fmt.Errorf("CFL agreement: %w", err)
	}
	add("%s", msg)
	if msg, err = checkHostEffectTable(); err != nil {
		return out, fmt.Errorf("host-effect table: %w", err)
	}
	add("%s", msg)
	if msg, err = checkRepairStrictPolicy(selfBin, tmpDir); err != nil {
		return out, fmt.Errorf("strict sandbox policy: %w", err)
	}
	add("%s", msg)
	if msg, err = checkRepairSuggestions(selfBin, tmpDir); err != nil {
		return out, fmt.Errorf("advisory suggestions: %w", err)
	}
	add("%s", msg)
	c := exec.Command("python3", "-m", "unittest", "discover", "-s", filepath.Join("tools", "claude_hook"))
	c.Env = append(os.Environ(), "PYTHONDONTWRITEBYTECODE=1", "NOETHER_LEDGER=off")
	if b, err := c.CombinedOutput(); err != nil {
		return out, fmt.Errorf("Claude Code-style guard hook tests (stdlib unittest): %v\n%s", err, tailString(string(b), 2000))
	}
	add("Claude Code-style guard hook (tools/claude_hook, Python stdlib, outside the Go core): unit tests pass; every allow (UNKNOWN) / deny (REFUTED) decision is appended to the existing Level 1 move ledger in its unchanged format")
	return out, nil
}

func checkRepairSubdirImports(selfBin, tmpDir string) (string, error) {
	root := filepath.Join(tmpDir, "subdir-repair")
	outside := filepath.Join(root, "outside")
	if err := gateMkTree(outside, map[string]string{"secret.noe": "let s = 1\n"}); err != nil {
		return "", err
	}
	leak := filepath.Join(outside, "leak.svg")
	const mainSrc = "import \"lib/util.noe\" as u\nlet r: Rat = 0.5f\nprintln(r)\n"
	okDir := filepath.Join(root, "ok")
	if err := gateMkTree(okDir, map[string]string{
		"main.noe": mainSrc, "lib/util.noe": "import \"inner/deep.noe\" as d\nlet three = 3\n", "lib/inner/deep.noe": "let two = 2\n",
		"lib/unrelated.noe": "let a = 1\n", "other.noe": "let b = 1\n", "lib/inner/extra.noe": "let c = 1\n",
	}); err != nil {
		return "", err
	}
	mainP := filepath.Join(okDir, "main.noe")
	files, findings := repair.ScreenClosure(mainP, mainSrc)
	sort.Strings(files)
	if len(findings) != 0 || !reflect.DeepEqual(files, []string{"lib/inner/deep.noe", "lib/util.noe"}) {
		return "", fmt.Errorf("import closure = %v findings=%v, want exactly lib/inner/deep.noe + lib/util.noe", files, findings)
	}
	rr, err := repair.AttemptWith(mainP, repair.Options{NoetherBin: selfBin})
	if err != nil || !rr.Repaired || !rr.Sealed || !strings.Contains(rr.PatchedSource, "rat_exact_ieee(0.5f)") || rr.AfterStatus == kernel.StatusProved || rr.AfterStatus == kernel.StatusCertified {
		return "", fmt.Errorf("nested-import repair: err=%v %+v", err, rr)
	}
	if b, _ := os.ReadFile(mainP); string(b) != mainSrc {
		return "", fmt.Errorf("dry-run repair modified main.noe")
	}
	type tc struct {
		name  string
		main  string
		files map[string]string
		link  func(dir string) error
	}
	imp := "import \"lib/a.noe\" as a\nprintln(1)\n"
	cases := []tc{
		{"absolute import", imp, map[string]string{"lib/a.noe": "import \"" + filepath.Join(outside, "secret.noe") + "\" as s\nlet a = 1\n"}, nil},
		{"dotdot", imp, map[string]string{"lib/a.noe": "import \"../main.noe\" as m\nlet a = 1\n"}, nil},
		{"home", imp, map[string]string{"lib/a.noe": "import \"~/x.noe\" as x\nlet a = 1\n"}, nil},
		{"plot_svg in nested import", imp, map[string]string{"lib/a.noe": "plot_svg(\"" + leak + "\", \"<svg/>\")\nlet a = 1\n"}, nil},
		{"symlinked file", imp, map[string]string{"lib/keep.noe": "let k = 1\n"}, func(d string) error {
			return os.Symlink(filepath.Join(outside, "secret.noe"), filepath.Join(d, "lib", "a.noe"))
		}},
		{"symlinked directory", imp, map[string]string{"keep.noe": "let k = 1\n"}, func(d string) error { return os.Symlink(outside, filepath.Join(d, "lib")) }},
	}
	for i, c := range cases {
		dir := filepath.Join(root, fmt.Sprintf("esc%d", i))
		c.files["main.noe"] = c.main
		if err := gateMkTree(dir, c.files); err != nil {
			return "", err
		}
		if c.link != nil {
			if err := c.link(dir); err != nil {
				return "", fmt.Errorf("%s: cannot set up symlink: %w", c.name, err)
			}
		}
		p := filepath.Join(dir, "main.noe")
		er, err := repair.AttemptWith(p, repair.Options{NoetherBin: selfBin, Apply: true})
		if err != nil || er.Refusal != "escape" || er.Repaired || er.Applied || er.PatchedSource != "" ||
			er.Verdict != repair.VerdictUnrepairable || er.AfterStatus != kernel.StatusRefuted || len(er.Escape) == 0 {
			return "", fmt.Errorf("%s was not refused as an escape: err=%v %+v", c.name, err, er)
		}
		if b, _ := os.ReadFile(p); string(b) != c.main {
			return "", fmt.Errorf("%s: main.noe was modified", c.name)
		}
		if _, err := os.Stat(leak); err == nil {
			return "", fmt.Errorf("%s: host file %s was created", c.name, leak)
		}
	}
	return fmt.Sprintf("Sub-directory imports: closure = lib/util.noe + lib/inner/deep.noe only (layout preserved, unrelated files not copied), repair REPAIRED+sealed (%s); %d escape variants (absolute, .., ~, symlinked file, symlinked dir, plot_svg in a nested import) -> UNREPAIRABLE/REFUTED, files untouched, no host write", rr.AfterStatus, len(cases)), nil
}

var (
	gateStaticCFLRe  = regexp.MustCompile(`alpha\*dt/dx\^2 = ([0-9.eE+-]+) > ([0-9.eE+-]+)`)
	gateRuntimeCFLRe = regexp.MustCompile(`cfl=([0-9.eE+-]+) exceeds limit=([0-9.eE+-]+)`)
)

func checkRepairCFLAgreement(selfBin string) (string, error) {
	const fx = "testdata/fail/13_pde_cfl_violation.noe"
	b, _ := exec.Command(selfBin, "check", fx).CombinedOutput()
	m := gateStaticCFLRe.FindStringSubmatch(string(b))
	if m == nil {
		return "", fmt.Errorf("noether check reported no E_CFL_VIOLATION number for %s: %s", fx, tailString(string(b), 400))
	}
	static, _ := strconv.ParseFloat(m[1], 64)
	// The runtime solver on the fixture's exact configuration and the builtin default (periodic) grid.
	_, rerr := pde.Heat1D(pde.Heat1DConfig{U0: []float64{0, 1, 0, -1, 0}, L: 1, Alpha: 1, Dt: 1, Steps: 5, Scheme: pde.HeatFTCS, Periodic: pde.DefaultPeriodic})
	if rerr == nil {
		return "", fmt.Errorf("runtime accepted the CFL-violating configuration")
	}
	rm := gateRuntimeCFLRe.FindStringSubmatch(rerr.Error())
	if rm == nil {
		return "", fmt.Errorf("runtime error carries no CFL number: %v", rerr)
	}
	runtime, _ := strconv.ParseFloat(rm[1], 64)
	if static != 25 || runtime != 25 {
		return "", fmt.Errorf("check reports CFL %v, runtime reports %v; both must be 25 (periodic default grid)", static, runtime)
	}
	rr, err := repair.Attempt(fx)
	if err != nil || !rr.Repaired || !rr.Sealed || len(rr.Patches) != 1 || !strings.Contains(rr.Patches[0].Strategy, "/64") || !strings.Contains(rr.Patches[0].Strategy, "steps 5 -> 320") {
		return "", fmt.Errorf("fixture 13 repair is not dt/64 with steps 5 -> 320: err=%v %+v", err, rr)
	}
	if len(rr.Rounds) != 1 || rr.Rounds[0].Accepted == nil || rr.Rounds[0].ErrorsAfter != 0 || len(rr.Rounds[0].RolledBack) != 0 {
		return "", fmt.Errorf("the first round must already verify with no rolled-back candidate (a repaired dt that fails at run time would be rolled back): %+v", rr.Rounds)
	}
	if err := runGoTests([]string{"./internal/pde"}, "CFL|Fixture13|RepairedDt"); err != nil {
		return "", err
	}
	return fmt.Sprintf("CFL agreement on %s: noether check and the pde.Heat1D runtime both report CFL=%v (limit 0.5); repair picks dt/64 with steps 5 -> 320 (dt*steps preserved), first candidate passes sealed; go test ./internal/pde CFL|Fixture13|RepairedDt passes", fx, static), nil
}

func checkHostEffectTable() (string, error) {
	repairSet := append([]string(nil), repair.HostEffectBuiltins()...)
	evalSet := append([]string(nil), eval.HostWritingBuiltins()...)
	sort.Strings(repairSet)
	sort.Strings(evalSet)
	if !reflect.DeepEqual(repairSet, evalSet) {
		return "", fmt.Errorf("repair escape screen %v != runtime host-writing builtins %v (they must derive from one table)", repairSet, evalSet)
	}
	hasPlot := false
	for _, n := range evalSet {
		hasPlot = hasPlot || n == "plot_svg"
		if !eval.IsHostEffectBuiltin(n) {
			return "", fmt.Errorf("%s is host-writing but eval.IsHostEffectBuiltin denies nothing", n)
		}
	}
	if !hasPlot {
		return "", fmt.Errorf("plot_svg is missing from the host-effect table: %v", evalSet)
	}
	if err := runGoTests([]string{"./internal/repair"}, "HostEffect|EffectTable|RuntimeSandbox"); err != nil {
		return "", err
	}
	if err := runGoTests([]string{"./internal/eval", "./internal/vm", "./internal/effects", "./internal/repair"}, "HostEffect|Sandbox|Hardcoded|Guard|EffectTable"); err != nil {
		return "", err
	}
	if err := runGoTests([]string{"./cmd/noether"}, "TestRunSandboxDeniesNonPlotSVGHostWriter"); err != nil {
		return "", err
	}
	return fmt.Sprintf("Registry-derived host-effect table: repair.HostEffectBuiltins() == eval.HostWritingBuiltins() (%s); runtime denial (VM, tree evaluator, effects audit) derives from the same table with no plot_svg literal left; a synthetic non-plot_svg writer is denied by run --sandbox on both engines", strings.Join(evalSet, ",")), nil
}

func checkRepairStrictPolicy(selfBin, tmpDir string) (string, error) {
	const kepler = "testdata/fail/01_unit_mismatch_kepler.noe"
	rr, err := repair.AttemptWith(kepler, repair.Options{NoetherBin: selfBin})
	if err != nil || !rr.Repaired {
		return "", fmt.Errorf("kepler: err=%v %+v", err, rr)
	}
	rec := rr.SandboxPolicy
	if rec == nil || !rec.Enforced || rec.AllowUnsandboxedCommands || rec.EnableWeakerNestedSandbox || rec.NetworkAllowed || rec.SHA256 != sandbox.StrictPolicy().Digest() {
		return "", fmt.Errorf("strict policy not recorded/enforced: %+v", rec)
	}
	src, _ := os.ReadFile(kepler)
	loosen := map[string]func(*sandbox.Policy){
		"allowUnsandboxedCommands":  func(p *sandbox.Policy) { p.AllowUnsandboxedCommands = true },
		"excludedCommands":          func(p *sandbox.Policy) { p.ExcludedCommands = []string{"noether"} },
		"enableWeakerNestedSandbox": func(p *sandbox.Policy) { p.EnableWeakerNestedSandbox = true },
		"sandbox disabled":          func(p *sandbox.Policy) { p.Enabled = false },
		"network domains":           func(p *sandbox.Policy) { p.Network.AllowedDomains = []string{"example.com"} },
	}
	var names []string
	for n := range loosen {
		names = append(names, n)
	}
	sort.Strings(names)
	for _, n := range names {
		pol := sandbox.StrictPolicy()
		loosen[n](&pol)
		f := filepath.Join(tmpDir, "policy-"+strconv.Itoa(len(n))+".noe")
		if err := os.WriteFile(f, src, 0o644); err != nil {
			return "", err
		}
		res, err := repair.AttemptWith(f, repair.Options{NoetherBin: selfBin, Policy: &pol, Apply: true})
		var se *repair.SealError
		if !errors.As(err, &se) || res.Repaired || res.Applied {
			return "", fmt.Errorf("weaker policy (%s) was not refused with *repair.SealError: err=%v %+v", n, err, res)
		}
		if b, _ := os.ReadFile(f); string(b) != string(src) {
			return "", fmt.Errorf("weaker policy (%s): file modified", n)
		}
		// the CLI refuses too, with exit code 3
		pj, _ := json.Marshal(map[string]any{"sandbox": pol})
		pf := f + ".policy.json"
		_ = os.WriteFile(pf, pj, 0o644)
		cmd := exec.Command(selfBin, "repair", f, "--apply", "--policy", pf)
		cmd.Env = append(os.Environ(), "NOETHER_LEDGER=off")
		_ = cmd.Run()
		if cmd.ProcessState == nil || cmd.ProcessState.ExitCode() != 3 {
			return "", fmt.Errorf("noether repair --policy (%s) must exit 3, got %v", n, cmd.ProcessState)
		}
		if b, _ := os.ReadFile(f); string(b) != string(src) {
			return "", fmt.Errorf("noether repair --policy (%s) modified the file", n)
		}
	}
	return fmt.Sprintf("Strict sandbox policy: repair records an enforced policy (sha256=%s, mode=%s, no unsandboxed commands, no weaker nested sandbox, no network); %d loosened policies (%s) -> *repair.SealError and CLI exit 3, files untouched",
		rec.SHA256[:12], rec.Mode, len(names), strings.Join(names, ", ")), nil
}

func checkRepairSuggestions(selfBin, tmpDir string) (string, error) {
	const src = "let r: Rat = 0.5f\nlet s = 0.1f + 0.2f\nprintln(r, s)\n"
	f := filepath.Join(tmpDir, "suggest.noe")
	if err := os.WriteFile(f, []byte(src), 0o644); err != nil {
		return "", err
	}
	res, err := repair.AttemptWith(f, repair.Options{NoetherBin: selfBin, Suggest: true, Apply: true})
	if err != nil || !res.Repaired || !res.Applied {
		return "", fmt.Errorf("repair+suggest+apply: err=%v %+v", err, res)
	}
	applied, _ := os.ReadFile(f)
	want := strings.Replace(src, "let r: Rat = 0.5f", "let r: Rat = rat_exact_ieee(0.5f)", 1)
	if string(applied) != want {
		return "", fmt.Errorf("the applied file must contain only the repair; got %q want %q", string(applied), want)
	}
	if len(res.Suggestions) == 0 {
		return "", fmt.Errorf("no suggestion produced for 'let s = 0.1f + 0.2f'")
	}
	for _, s := range res.Suggestions {
		measured := false
		for _, m := range s.Metrics {
			measured = measured || m.Measured
		}
		if !s.Advisory || s.Applied || !s.Verified || s.Status != kernel.StatusChecked || !measured {
			return "", fmt.Errorf("suggestion %s must be advisory, unapplied, verified, CHECKED, with a measured metric: %+v", s.Class, s)
		}
		if s.Status == kernel.StatusProved || s.Status == kernel.StatusCertified {
			return "", fmt.Errorf("suggestion %s has rank %s", s.Class, s.Status)
		}
		if strings.Contains(string(applied), strings.TrimSpace(s.NewLine)) && strings.TrimSpace(s.NewLine) != "" && s.NewLine != s.OldLine {
			return "", fmt.Errorf("suggestion %s leaked into the applied file", s.Class)
		}
	}
	return fmt.Sprintf("Suggestions are advisory: with Suggest+Apply the file contains only the verified repair; %d suggestion(s), each Advisory, not Applied, Verified in the sealed sandbox, status=%s (never PROVED/CERTIFIED) with a measured metric", len(res.Suggestions), kernel.StatusChecked), nil
}
