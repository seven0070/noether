package main

import (
	"context"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"time"

	"noether/internal/cells"
	"noether/internal/codegen"
	"noether/internal/crosscheck"
	"noether/internal/effects"
	"noether/internal/envelope"
	"noether/internal/kernel"
	"noether/internal/pkgcert"
	"noether/internal/registry"
	"noether/internal/repair"
	"noether/internal/rsi"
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
	if swRep.Refuted != 0 || swRep.Passed != 3 || !swRep.AllCleaned {
		fmt.Fprintf(os.Stderr, "[L4 FAIL] sandboxed swarm: %+v\n", swRep)
		return 1
	}
	fmt.Printf("[L4 PASS] 3-Worker Isolated Swarm (%s) verified %d/%d clean, all sandboxes cleaned\n",
		swRep.IsolationMode, swRep.Passed, swRep.TotalTargets)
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

	// L10 (registry): signed Ed25519 publish -> VerifyAll -> install round-trip, with the standalone
	// verifier as a mandatory admission gate and wrong-key / tampered-blob rejection controls.
	regMsg, err := checkRegistryRoundTrip(goVerify, tmpDir, loadedPkg)
	if err != nil {
		fmt.Fprintf(os.Stderr, "[L10 FAIL] registry: %v\n", err)
		return 1
	}
	fmt.Printf("[L10 PASS] %s\n", regMsg)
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
	want := func(r crosscheck.Report, err error, status string) error {
		if err != nil || r.Status != status {
			return fmt.Errorf("%s: want %s, got err=%v %s", r.Kind, status, err, r)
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

	// Unsupported rules: honest abstention.
	sosCert := filepath.Join(tmpDir, "sos.cert.json")
	if b, err := exec.Command(selfBin, "run", "--cert="+sosCert, "examples/02_sos_and_quintic_root.noe").CombinedOutput(); err != nil {
		return nil, fmt.Errorf("generating SOS cert: %v\n%s", err, b)
	}
	ru, err := crosscheck.CrossCheckCert(goVerify, pyVerify, sosCert)
	if err != nil || ru.Status != crosscheck.StatusPartialUnsupported || ru.Agreed || ru.Go.Exit != 0 || ru.Python.Exit != 3 {
		return nil, fmt.Errorf("SOS cert should be PARTIAL_UNSUPPORTED (go VALID, python exit 3): err=%v %s", err, ru)
	}
	out = append(out, "[L10 PASS] Dual-Verifier honesty: SOS/IntervalBound cert is PARTIAL_UNSUPPORTED (Go VALID; Python exit 3 = abstained, did NOT verify it; no agreement claimed)")
	return out, nil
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
