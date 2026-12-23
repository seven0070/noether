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
	"noether/internal/effects"
	"noether/internal/envelope"
	"noether/internal/kernel"
	"noether/internal/pkgcert"
	"noether/internal/repair"
	"noether/internal/rsi"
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
// across all 10 layers on real files in this repository.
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

	fmt.Println("=== NOETHER LEVEL 1 -> LEVEL 10 END-TO-END VERIFICATION GATE ===")

	// L1: Verify-cert + Move Ledger
	certPath := filepath.Join(tmpDir, "selfcheck.cert.json")
	if out, err := exec.Command(selfBin, "prove", "bootstrap/noether_selfcheck.noe", "--cert="+certPath).CombinedOutput(); err != nil {
		fmt.Fprintf(os.Stderr, "[L1 FAIL] prove bootstrap/noether_selfcheck.noe: %v\n%s", err, string(out))
		return 1
	}
	fmt.Println("[L1 PASS] Fast Verifier + Move Ledger + selfcheck theorems PROVED")

	// L2: External Solver Subprocess Bridge + Proof-Carrying Envelope
	unsatCNF := filepath.Join(tmpDir, "unsat.cnf")
	_ = os.WriteFile(unsatCNF, []byte("p cnf 1 2\n1 0\n-1 0\n"), 0o644)
	extRes, err := solverbridge.RunExternalDRAT(context.Background(), "/bin/sh",
		[]string{"-c", "printf '0\\n' > \"$1\"", "--", "{drat}"}, unsatCNF, 5*time.Second)
	if err != nil || !extRes.Verdict.Valid || extRes.VerifiedStatus != kernel.StatusProved {
		fmt.Fprintf(os.Stderr, "[L2 FAIL] external solver bridge: %+v %v\n", extRes, err)
		return 1
	}
	fmt.Printf("[L2 PASS] External Solver Bridge + Proof-Carrying Envelope (%s)\n", extRes.VerifiedStatus)

	// L3: Shortcut Formula Harvest & Lookup
	cb, _ := os.ReadFile(certPath)
	var scCert kernel.Cert
	_ = json.Unmarshal(cb, &scCert)
	lib := &shortcuts.Library{Schema: shortcuts.SchemaV1}
	added, err := lib.HarvestCert("bootstrap/noether_selfcheck.noe", &scCert)
	if err != nil || added == 0 {
		fmt.Fprintf(os.Stderr, "[L3 FAIL] shortcuts harvest: added=%d err=%v\n", added, err)
		return 1
	}
	fmt.Printf("[L3 PASS] Verified Shortcut Library harvested %d PROVED/CERTIFIED lemmas\n", added)

	// L4 & L5: Isolated N-Worker Swarm + Verifier-Gated RSI Cycle
	rsiRep := rsi.RunCycle(1, []string{
		"bootstrap/noether_selfcheck.noe",
		"examples/02_sos_and_quintic_root.noe",
		"testdata/fail/01_unit_mismatch_kepler.noe",
	}, 3)
	if rsiRep.RolledBack != 0 || rsiRep.PromotedRepairs != 1 {
		fmt.Fprintf(os.Stderr, "[L4/L5 FAIL] %s\n", rsiRep.Summary)
		return 1
	}
	fmt.Printf("[L4 PASS] 3-Worker Isolated Swarm verified %d/%d targets clean\n", rsiRep.SwarmReport.VerifiedClean, rsiRep.SwarmReport.TotalTargets)
	fmt.Printf("[L5 PASS] Verifier-Gated RSI promoted %d verified sandbox repair, 0 rollbacks\n", rsiRep.PromotedRepairs)

	// L6: .noe -> Go + WebAssembly Compilation
	cg, err := codegen.EmitGo("bootstrap/noether_selfcheck.noe")
	if err != nil {
		fmt.Fprintf(os.Stderr, "[L6 FAIL] codegen: %v\n", err)
		return 1
	}
	goFile := filepath.Join(tmpDir, "selfcheck.go")
	wasmFile := filepath.Join(tmpDir, "selfcheck.wasm")
	_ = os.WriteFile(goFile, []byte(cg.GoSource), 0o644)
	wcmd := exec.Command("go", "build", "-o", wasmFile, goFile)
	wcmd.Env = append(os.Environ(), "GOOS=js", "GOARCH=wasm", "CGO_ENABLED=0")
	if wout, err := wcmd.CombinedOutput(); err != nil {
		fmt.Fprintf(os.Stderr, "[L6 FAIL] wasm build: %v\n%s", err, string(wout))
		return 1
	}
	fmt.Printf("[L6 PASS] .noe -> Go + WebAssembly built cleanly (status=%s)\n", cg.CodegenStatus)

	// L7: Atomic Symbol Cell Mesh
	cm, err := cells.Analyze("bootstrap/noether_selfcheck.noe")
	if err != nil || cm.RefutedCells != 0 {
		fmt.Fprintf(os.Stderr, "[L7 FAIL] cells: %+v %v\n", cm, err)
		return 1
	}
	fmt.Printf("[L7 PASS] Atomic Symbol Mesh verified %d cells, 0 refuted (overall=%s)\n", cm.TotalCells, cm.OverallStatus)

	// L8: Self-Aware Isolated Sandbox Auto-Repair
	rr, err := repair.Attempt("testdata/fail/01_unit_mismatch_kepler.noe")
	if err != nil || !rr.Repaired {
		fmt.Fprintf(os.Stderr, "[L8 FAIL] repair: %+v %v\n", rr, err)
		return 1
	}
	fmt.Printf("[L8 PASS] Sandbox Auto-Repair fixed Kepler E_DIM_MISMATCH (%s -> %s)\n", rr.BeforeStatus, rr.AfterStatus)

	// L9: Honest Effect Boundaries (pure theorems + io script)
	effRep, err := effects.Audit("bootstrap/noether_selfcheck.noe")
	if err != nil || effRep.Status == kernel.StatusRefuted {
		fmt.Fprintf(os.Stderr, "[L9 FAIL] effects audit: %+v %v\n", effRep, err)
		return 1
	}
	fmt.Printf("[L9 PASS] Effect Boundary Audit passed (pure theorems verified, file_effects=%v)\n", effRep.FileEffects)

	// L10: Translation Validation + Offline Proof-Carrying Package Verification
	tvPkg := filepath.Join(tmpDir, "selfcheck.tv.pkg.json")
	tvRep, err := transval.Validate(selfBin, "bootstrap/noether_selfcheck.noe", tvPkg)
	if err != nil || !tvRep.Equivalent {
		fmt.Fprintf(os.Stderr, "[L10 FAIL] transval: %v\n", err)
		return 1
	}
	loadedPkg, err := pkgcert.ReadJSON(tvPkg)
	if err != nil || pkgcert.Verify(loadedPkg) != nil {
		fmt.Fprintf(os.Stderr, "[L10 FAIL] pkgcert verify failed\n")
		return 1
	}
	// Also confirm untrusted envelope check passes on the proved bootstrap cert.
	envVerdict := envelope.Verify(&envelope.Envelope{
		Schema: envelope.SchemaV1, Origin: "bootstrap-selfcheck", Kind: "cert", Cert: &scCert,
	})
	if !envVerdict.Valid {
		fmt.Fprintf(os.Stderr, "[L10 FAIL] bootstrap cert envelope invalid: %+v\n", envVerdict)
		return 1
	}
	fmt.Printf("[L10 PASS] Translation Validation (%q == %q, status=%s) + Offline Proof-Carrying Package + Selfcheck Cert (%s)\n",
		tvRep.RefOutput, tvRep.CompiledOutput, tvRep.VerifiedStatus, envVerdict.VerifiedStatus)
	fmt.Println("=== ALL 10 LEVELS PASSED ===")
	return 0
}
