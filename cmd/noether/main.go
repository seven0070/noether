package main

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"flag"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"time"

	"noether/internal/ast"
	"noether/internal/diag"
	"noether/internal/eval"
	"noether/internal/kernel"
	"noether/internal/loader"
	"noether/internal/repl"
	"noether/internal/types"
	"noether/internal/value"
	"noether/internal/vm"
)

// defaultEngine is the bytecode VM (verified by TestVMDiffParity); --engine=tree stays as reference oracle.
const defaultEngine = "vm"

func main() {
	if len(os.Args) < 2 {
		usage()
		os.Exit(2)
	}
	cmd := os.Args[1]
	args := os.Args[2:]
	switch cmd {
	case "run":
		os.Exit(cmdRun(args))
	case "check":
		os.Exit(cmdCheck(args))
	case "prove":
		os.Exit(cmdProve(args))
	case "verify-cert":
		os.Exit(cmdVerifyCert(args))
	case "test":
		os.Exit(cmdTest(args))
	case "repl":
		os.Exit(cmdREPL(args))
	case "ast":
		os.Exit(cmdAST(args))
	case "fmt":
		os.Exit(cmdFmt(args))
	case "doc":
		os.Exit(cmdDoc(args))
	case "bench":
		os.Exit(cmdBench(args))
	case "verify-ai":
		os.Exit(cmdVerifyAI(args))
	case "export-cnf":
		os.Exit(cmdExportCNF(args))
	case "solve-dimacs":
		os.Exit(cmdSolveDIMACS(args))
	case "discover":
		os.Exit(cmdDiscover(args))
	case "ledger":
		os.Exit(cmdLedger(args))
	case "cells":
		os.Exit(cmdCells(args))
	case "build-go":
		os.Exit(cmdBuildGo(args))
	case "pack":
		os.Exit(cmdPack(args))
	case "verify-pkg":
		os.Exit(cmdVerifyPkg(args))
	case "repair":
		os.Exit(cmdRepair(args))
	case "verify-envelope":
		os.Exit(cmdVerifyEnvelope(args))
	case "solve-ext":
		os.Exit(cmdSolveExt(args))
	case "shortcuts":
		os.Exit(cmdShortcuts(args))
	case "swarm":
		os.Exit(cmdSwarm(args))
	case "rsi":
		os.Exit(cmdRSI(args))
	case "audit-effects":
		os.Exit(cmdAuditEffects(args))
	case "transval":
		os.Exit(cmdTransval(args))
	case "level10-check":
		os.Exit(cmdLevel10Check(args))
	case "help", "-h", "--help":
		usage()
		os.Exit(0)
	default:
		fmt.Fprintf(os.Stderr, "unknown command %q\n", cmd)
		usage()
		os.Exit(2)
	}
}

func usage() {
	fmt.Fprintln(os.Stderr, "usage: noether <run|check|prove|verify-cert|test|repl|ast|fmt|doc|bench|verify-ai|export-cnf|solve-dimacs|discover|ledger> [flags] [path]")
	fmt.Fprintln(os.Stderr, "commands:")
	fmt.Fprintln(os.Stderr, "  run          [--engine=vm|tree] [--cert=path] [--strict] [--runtime-contracts] [--json] <file.noe>")
	fmt.Fprintln(os.Stderr, "  check        [--strict] [--runtime-contracts] [--json] <file.noe>")
	fmt.Fprintln(os.Stderr, "  prove        [--engine=vm|tree] [--cert=path] [--timeout=30] [--strict] [--json] <file.noe>")
	fmt.Fprintln(os.Stderr, "  verify-cert  [--strict] [--json] <cert.json>")
	fmt.Fprintln(os.Stderr, "  test         [--engine=vm|tree] [-v] [--runtime-contracts] [--json] [path...]")
	fmt.Fprintln(os.Stderr, "  repl         [--engine=vm|tree] [--runtime-contracts] [--max-steps=N] [--max-depth=N]")
	fmt.Fprintln(os.Stderr, "  ast          [--json|--raw] <file.noe>")
	fmt.Fprintln(os.Stderr, "  fmt          [--check|--write] <paths...>")
	fmt.Fprintln(os.Stderr, "  doc          [--json] <file|dir|builtin>")
	fmt.Fprintln(os.Stderr, "  bench        [--engine=vm|tree|all] [--workers=1,4] [--runs=N] [--json] <file.noe>")
	fmt.Fprintln(os.Stderr, "  verify-ai    [--mode=auto|json|ndjson|rpc] [--file=<p>] [--worker] [--allow-import=<dirs>] [--engine=vm|tree] [--demo-loop]")
	fmt.Fprintln(os.Stderr, "  export-cnf   --kind=<php|schur|rado|vdw|vdw_asym|ramsey> [params...] --out=<path.cnf>")
	fmt.Fprintln(os.Stderr, "  solve-dimacs [--mode=v2|v3|cnc] [--workers=N] [--depth=D] [--restart=glucose|luby] [--drat=<p>] [--model=<p>] [--json] [--max-conflicts=N] [--timeout=S] <file.cnf>")
	fmt.Fprintln(os.Stderr, "  discover     --track=<a|b|c|all> --out-dir=<dir> [--mode=v3|cnc] [--workers=N] [--wlog-first-zero] [--raw]")
	fmt.Fprintln(os.Stderr, "  ledger       [summary|recent|recall <file.noe>] [--json] [--limit=N] [--path=file]")
}

func cmdRun(args []string) int {
	fs := flag.NewFlagSet("run", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	engine := fs.String("engine", defaultEngine, "execution engine: vm or tree")
	maxSteps := fs.Int64("max-steps", value.DefaultMaxSteps, "maximum execution steps")
	maxDepth := fs.Int("max-depth", eval.DefaultMaxCallDepth, "maximum call depth")
	certPath := fs.String("cert", "", "write cert/v1 or cert/v2 JSON to path")
	runtimeContracts := fs.Bool("runtime-contracts", false, "enable runtime contract checks")
	strict := fs.Bool("strict", false, "treat UNKNOWN obligations as exit code 2")
	asJSON := fs.Bool("json", false, "output structured JSON")
	sandboxed := fs.Bool("sandbox", false, "deny host effects (plot_svg, imports outside the file's directory) with E_SANDBOX_DENIED; caps allocation and stdout")
	file, err := parseFlagsAndPositional(fs, args)
	if err != nil || file == "" {
		fmt.Fprintln(os.Stderr, "usage: noether run [flags] <file.noe>")
		return 2
	}
	if err := validateEngine(*engine, false); err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}
	if err := validateExecLimits(*maxSteps, *maxDepth); err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}

	moveStart := time.Now()
	loadOpts := loader.LoadOptions{}
	if *sandboxed {
		abs, aerr := filepath.Abs(file)
		if aerr != nil {
			fmt.Fprintf(os.Stderr, "error: %v\n", aerr)
			return 2
		}
		loadOpts.AllowedImportDirs = []string{filepath.Dir(abs)}
	}
	g, lbag := loader.LoadWithOptions(file, loadOpts)
	if lbag != nil && lbag.HasErrors() {
		emitDiags(lbag, g.Sources, *asJSON)
		code, hint := firstDiagInfo(lbag)
		recordMove("run", file, "", *engine, kernel.StatusRefuted, 1, moveStart, 0, "", code, hint)
		return 1
	}
	prog, tbag := types.CheckProgram(g, types.Options{
		Strict:           *strict,
		RuntimeContracts: *runtimeContracts,
	})
	if tbag != nil && tbag.HasErrors() {
		emitDiags(tbag, g.Sources, *asJSON)
		code, hint := firstDiagInfo(tbag)
		ec := 1
		st := kernel.StatusRefuted
		if *strict && hasOnlyUnknown(tbag) {
			ec = 2
			st = kernel.StatusUnknown
		}
		recordMove("run", file, sourceSHA256(g), *engine, st, ec, moveStart, 0, "", code, hint)
		return ec
	}
	if tbag != nil && len(tbag.Items) > 0 && !*asJSON {
		fmt.Fprintln(os.Stderr, tbag.Render(g.Sources))
	}

	evalOpts := eval.Options{
		MaxSteps:         *maxSteps,
		MaxDepth:         *maxDepth,
		RuntimeContracts: *runtimeContracts,
		Sandbox:          *sandboxed,
	}
	if *asJSON {
		evalOpts.Stdout = func(string) {}
	}
	res, rerr := runProgramWithEngine(prog, evalOpts, *engine)

	if *certPath != "" && res != nil {
		cert := eval.FinalizeAutoCert(sourceSHA256(g), res.Obligations)
		if werr := kernel.WriteJSON(*certPath, cert); werr != nil {
			fmt.Fprintf(os.Stderr, "error writing cert %q: %v\n", *certPath, werr)
			return 1
		}
	}

	if rerr != nil {
		emitErr(rerr, g.Sources, *asJSON)
		code, hint := errCodeAndHint(rerr)
		recordMove("run", file, sourceSHA256(g), *engine, kernel.StatusRefuted, 1, moveStart, 0, "", code, hint)
		return 1
	}
	recordMove("run", file, sourceSHA256(g), *engine, weakestStatus(res.Obligations), 0, moveStart, len(res.Obligations), "", "", "")

	if *asJSON {
		out := map[string]any{
			"status":      "ok",
			"engine":      *engine,
			"value":       value.FormatRepr(res.Value),
			"steps":       res.Meter.Steps,
			"ops":         res.Meter.Ops,
			"obligations": len(res.Obligations),
		}
		if *certPath != "" {
			out["cert"] = *certPath
		}
		writeJSON(out)
	}

	if *strict {
		for _, o := range res.Obligations {
			if o.Status == kernel.StatusUnknown {
				return 2
			}
		}
	}
	return 0
}

func cmdCheck(args []string) int {
	fs := flag.NewFlagSet("check", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	strict := fs.Bool("strict", false, "strict verification (UNKNOWN -> exit 2)")
	runtimeContracts := fs.Bool("runtime-contracts", false, "emit runtime guards for unproved contracts")
	asJSON := fs.Bool("json", false, "output structured JSON")
	file, err := parseFlagsAndPositional(fs, args)
	if err != nil || file == "" {
		fmt.Fprintln(os.Stderr, "usage: noether check [flags] <file.noe>")
		return 2
	}

	g, lbag := loader.Load(file)
	if lbag != nil && lbag.HasErrors() {
		emitDiags(lbag, g.Sources, *asJSON)
		return 1
	}
	prog, tbag := types.CheckProgram(g, types.Options{
		Strict:           *strict,
		RuntimeContracts: *runtimeContracts,
	})
	if tbag != nil && tbag.HasErrors() {
		emitDiags(tbag, g.Sources, *asJSON)
		if *strict && hasOnlyUnknown(tbag) {
			return 2
		}
		return 1
	}
	if *asJSON {
		diags := []diag.Diagnostic{}
		if tbag != nil {
			diags = tbag.Items
		}
		writeJSON(map[string]any{
			"status":      "ok",
			"file":        file,
			"obligations": len(prog.Obligations),
			"diagnostics": diags,
		})
	} else if tbag != nil && len(tbag.Items) > 0 {
		fmt.Fprintln(os.Stderr, tbag.Render(g.Sources))
	}
	return 0
}

func cmdProve(args []string) int {
	fs := flag.NewFlagSet("prove", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	engine := fs.String("engine", defaultEngine, "execution engine: vm or tree")
	certPath := fs.String("cert", "", "write cert/v1 or cert/v2 JSON to path")
	timeout := fs.Int("timeout", 30, "solver timeout in seconds")
	maxSteps := fs.Int64("max-steps", value.DefaultMaxSteps, "maximum execution steps")
	maxDepth := fs.Int("max-depth", eval.DefaultMaxCallDepth, "maximum call depth")
	strict := fs.Bool("strict", false, "exit 2 if overall status is UNKNOWN")
	asJSON := fs.Bool("json", false, "output structured JSON")
	file, err := parseFlagsAndPositional(fs, args)
	if err != nil || file == "" {
		fmt.Fprintln(os.Stderr, "usage: noether prove [flags] <file.noe>")
		return 2
	}
	if err := validateEngine(*engine, false); err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}
	if err := validateExecLimits(*maxSteps, *maxDepth); err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}
	if *timeout <= 0 {
		fmt.Fprintln(os.Stderr, "error: --timeout must be > 0")
		return 2
	}

	proveStart := time.Now()
	g, lbag := loader.Load(file)
	if lbag != nil && lbag.HasErrors() {
		emitDiags(lbag, g.Sources, *asJSON)
		code, hint := firstDiagInfo(lbag)
		recordMove("prove", file, "", *engine, kernel.StatusRefuted, 1, proveStart, 0, "", code, hint)
		return 1
	}
	prog, tbag := types.CheckProgram(g, types.Options{Strict: true})
	if tbag != nil && tbag.HasErrors() {
		emitDiags(tbag, g.Sources, *asJSON)
		if hasOnlyUnknown(tbag) {
			return 2
		}
		return 1
	}
	evalOpts := eval.Options{
		MaxSteps: *maxSteps,
		MaxDepth: *maxDepth,
	}
	if *asJSON {
		evalOpts.Stdout = func(string) {}
	}
	type proveResult struct {
		res *eval.RunResult
		err error
	}
	ch := make(chan proveResult, 1)
	go func() {
		r, e := runProgramWithEngine(prog, evalOpts, *engine)
		ch <- proveResult{res: r, err: e}
	}()
	timer := time.NewTimer(time.Duration(*timeout) * time.Second)
	defer timer.Stop()
	var res *eval.RunResult
	var rerr error
	select {
	case out := <-ch:
		res, rerr = out.res, out.err
	case <-timer.C:
		emitErr(&diag.RuntimeError{Diag: diag.Diagnostic{
			Code:     "E_TIMEOUT",
			Severity: "error",
			Span:     diag.Span{File: file, Line: 1, Col: 1},
			Message:  fmt.Sprintf("prove timed out after %ds", *timeout),
		}}, g.Sources, *asJSON)
		return 1
	}
	if rerr != nil {
		emitErr(rerr, g.Sources, *asJSON)
		return 1
	}

	cert := eval.FinalizeAutoCert(sourceSHA256(g), res.Obligations)
	proveExit := 0
	if cert.OverallStatus == kernel.StatusRefuted {
		proveExit = 1
	} else if cert.OverallStatus == kernel.StatusUnknown && *strict {
		proveExit = 2
	}
	recordMove("prove", file, sourceSHA256(g), *engine, cert.OverallStatus, proveExit, proveStart, len(cert.Obligations), cert.KernelDigestSHA256, "", "")
	if *certPath != "" {
		if werr := kernel.WriteJSON(*certPath, cert); werr != nil {
			fmt.Fprintf(os.Stderr, "error writing cert %q: %v\n", *certPath, werr)
			return 1
		}
	}

	if *asJSON {
		writeJSON(cert)
	} else {
		fmt.Printf("overall_status: %s (%d obligations)\n", cert.OverallStatus, len(cert.Obligations))
		for _, o := range cert.Obligations {
			fmt.Printf("  [%s] %s (%s): %s\n", o.Status, o.ID, o.Rule, o.Goal)
		}
	}

	if cert.OverallStatus == kernel.StatusRefuted {
		return 1
	}
	if cert.OverallStatus == kernel.StatusUnknown && *strict {
		return 2
	}
	return 0
}

// cmdVerifyCert invokes internal/kernel ONLY — zero dependency on solver/eval/types!
func cmdVerifyCert(args []string) int {
	fs := flag.NewFlagSet("verify-cert", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	strict := fs.Bool("strict", false, "exit 2 if overall status is UNKNOWN")
	asJSON := fs.Bool("json", false, "output structured JSON")
	certPath, err := parseFlagsAndPositional(fs, args)
	if err != nil || certPath == "" {
		fmt.Fprintln(os.Stderr, "usage: noether verify-cert [flags] <cert.json>")
		return 2
	}

	vcStart := time.Now()
	cert, rerr := kernel.ReadJSON(certPath)
	if rerr != nil {
		if *asJSON {
			writeJSON(map[string]any{"valid": false, "error": rerr.Error()})
		} else if strings.HasPrefix(rerr.Error(), "error[") {
			fmt.Fprintf(os.Stderr, "%v\n", rerr)
		} else {
			fmt.Fprintf(os.Stderr, "error[E_CERT_INVALID]: %v\n", rerr)
		}
		return 1
	}
	if verr := kernel.Verify(cert); verr != nil {
		if *asJSON {
			writeJSON(map[string]any{"valid": false, "error": verr.Error()})
		} else {
			fmt.Fprintf(os.Stderr, "%v\n", verr)
		}
		return 1
	}

	vcExit := 0
	if *strict && cert.OverallStatus == kernel.StatusUnknown {
		vcExit = 2
	}
	recordMove("verify-cert", certPath, cert.SourceSHA256, "kernel", cert.OverallStatus, vcExit, vcStart, len(cert.Obligations), cert.KernelDigestSHA256, "", "")
	if *asJSON {
		writeJSON(map[string]any{
			"valid":          true,
			"schema":         cert.Schema,
			"overall_status": cert.OverallStatus,
			"obligations":    len(cert.Obligations),
			"digest":         cert.KernelDigestSHA256,
		})
	} else {
		fmt.Printf("VALID: %s (%s, %d obligations, digest=%s)\n",
			certPath, cert.OverallStatus, len(cert.Obligations), cert.KernelDigestSHA256[:min(16, len(cert.KernelDigestSHA256))])
	}

	if *strict && cert.OverallStatus == kernel.StatusUnknown {
		return 2
	}
	return 0
}

func cmdTest(args []string) int {
	fs := flag.NewFlagSet("test", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	engine := fs.String("engine", defaultEngine, "execution engine: vm or tree")
	asJSON := fs.Bool("json", false, "output structured JSON")
	verbose := fs.Bool("v", false, "verbose output")
	maxSteps := fs.Int64("max-steps", value.DefaultMaxSteps, "maximum execution steps")
	maxDepth := fs.Int("max-depth", eval.DefaultMaxCallDepth, "maximum call depth")
	runtimeContracts := fs.Bool("runtime-contracts", false, "enable runtime contract checks")
	paths, err := parseFlagsAndMultiPositional(fs, args)
	if err != nil {
		fmt.Fprintln(os.Stderr, "usage: noether test [flags] [path...]")
		return 2
	}
	if err := validateEngine(*engine, false); err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}
	if err := validateExecLimits(*maxSteps, *maxDepth); err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}
	if len(paths) == 0 {
		paths = []string{"."}
	}

	files, missing, ferr := collectNoeFiles(paths)
	if ferr != nil {
		b := &diag.Bag{}
		b.Error("E_IMPORT_NOT_FOUND", diag.Span{File: missing, Line: 1, Col: 1}, ferr.Error())
		emitDiags(b, map[string]string{}, *asJSON)
		return 1
	}
	if len(files) == 0 {
		if *asJSON {
			writeJSON(map[string]any{"engine": *engine, "passed": 0, "failed": 0, "files": 0})
		} else {
			fmt.Println("no .noe test files found")
		}
		return 0
	}

	totalPass, totalFail := 0, 0
	for _, f := range files {
		g, lbag := loader.Load(f)
		if lbag != nil && lbag.HasErrors() {
			totalFail++
			emitDiags(lbag, g.Sources, *asJSON)
			continue
		}
		prog, tbag := types.CheckProgram(g, types.Options{RuntimeContracts: *runtimeContracts})
		if tbag != nil && tbag.HasErrors() {
			totalFail++
			emitDiags(tbag, g.Sources, *asJSON)
			continue
		}
		evalOpts := eval.Options{
			MaxSteps:         *maxSteps,
			MaxDepth:         *maxDepth,
			RuntimeContracts: *runtimeContracts,
		}
		if *asJSON {
			evalOpts.Stdout = func(string) {}
		}
		p, fl, rerr := runTestsWithEngine(prog, evalOpts, *engine)
		totalPass += p
		totalFail += fl
		if *verbose && !*asJSON {
			fmt.Printf("%s: %d passed, %d failed\n", f, p, fl)
		}
		if rerr != nil && !*asJSON {
			fmt.Fprintf(os.Stderr, "  %v\n", rerr)
		}
	}

	if *asJSON {
		writeJSON(map[string]any{
			"engine": *engine,
			"files":  len(files),
			"passed": totalPass,
			"failed": totalFail,
		})
	} else {
		fmt.Printf("tests: %d passed, %d failed (%d files)\n", totalPass, totalFail, len(files))
	}
	if totalFail > 0 {
		return 1
	}
	return 0
}

func cmdREPL(args []string) int {
	fs := flag.NewFlagSet("repl", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	engine := fs.String("engine", defaultEngine, "execution engine: vm or tree")
	maxSteps := fs.Int64("max-steps", value.DefaultMaxSteps, "maximum execution steps")
	maxDepth := fs.Int("max-depth", eval.DefaultMaxCallDepth, "maximum call depth")
	runtimeContracts := fs.Bool("runtime-contracts", false, "enable runtime contract checks")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if err := validateEngine(*engine, false); err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}
	if err := validateExecLimits(*maxSteps, *maxDepth); err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}
	if err := repl.StartWithVMOptions(os.Stdin, os.Stdout, eval.Options{
		MaxSteps:         *maxSteps,
		MaxDepth:         *maxDepth,
		RuntimeContracts: *runtimeContracts,
	}, *engine, buildVMOptions); err != nil {
		fmt.Fprintf(os.Stderr, "repl error: %v\n", err)
		return 1
	}
	return 0
}

func cmdAST(args []string) int {
	fs := flag.NewFlagSet("ast", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	asJSON := fs.Bool("json", false, "output AST as JSON")
	raw := fs.Bool("raw", false, "output raw Go struct dump")
	file, err := parseFlagsAndPositional(fs, args)
	if err != nil || file == "" {
		fmt.Fprintln(os.Stderr, "usage: noether ast [flags] <file.noe>")
		return 2
	}

	g, lbag := loader.Load(file)
	if lbag != nil && lbag.HasErrors() {
		emitDiags(lbag, g.Sources, *asJSON)
		return 1
	}
	mod := g.Modules[g.Entry]
	if mod == nil || mod.File == nil {
		fmt.Fprintf(os.Stderr, "error: empty module %s\n", file)
		return 1
	}
	switch {
	case *asJSON:
		writeJSONCompact(mod.File)
	case *raw:
		fmt.Printf("%#v\n", mod.File)
	default:
		fmt.Print(ast.Print(*mod.File))
	}
	return 0
}

type benchWorkerEntry struct {
	Engine   string  `json:"engine"`
	Workers  int     `json:"workers"`
	TotalMS  float64 `json:"total_ms"`
	AvgRunMS float64 `json:"avg_run_ms"`
	Speedup  float64 `json:"speedup,omitempty"`
}

func cmdBench(args []string) int {
	fs := flag.NewFlagSet("bench", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	engine := fs.String("engine", "all", "execution engine: vm, tree, or all")
	workersSpec := fs.String("workers", "", "comma-separated worker counts (e.g. 1,4)")
	runs := fs.Int("runs", 5, "number of benchmark iterations")
	maxSteps := fs.Int64("max-steps", value.DefaultMaxSteps, "maximum execution steps")
	maxDepth := fs.Int("max-depth", eval.DefaultMaxCallDepth, "maximum call depth")
	asJSON := fs.Bool("json", false, "output structured JSON")
	file, err := parseFlagsAndPositional(fs, args)
	if err != nil || file == "" {
		fmt.Fprintln(os.Stderr, "usage: noether bench [--engine=vm|tree|all] [--workers=1,4] [--runs=N] [--json] <file.noe>")
		return 2
	}
	if err := validateEngine(*engine, true); err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}
	if err := validateExecLimits(*maxSteps, *maxDepth); err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}
	if *runs <= 0 {
		fmt.Fprintf(os.Stderr, "error: --runs must be > 0, got %d\n", *runs)
		return 2
	}
	workerList, werr := parseWorkersList(*workersSpec)
	if werr != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", werr)
		return 2
	}

	g, lbag := loader.Load(file)
	if lbag != nil && lbag.HasErrors() {
		emitDiags(lbag, g.Sources, *asJSON)
		return 1
	}
	prog, tbag := types.CheckProgram(g, types.Options{})
	if tbag != nil && tbag.HasErrors() {
		emitDiags(tbag, g.Sources, *asJSON)
		return 1
	}

	evalOpts := eval.Options{MaxSteps: *maxSteps, MaxDepth: *maxDepth}
	if *asJSON {
		evalOpts.Stdout = func(string) {}
	}

	measure := func(eng string, workers int) (time.Duration, error) {
		if workers > 0 {
			prev := runtime.GOMAXPROCS(workers)
			defer runtime.GOMAXPROCS(prev)
		}
		start := time.Now()
		if err := runBenchWithEngine(prog, evalOpts, *runs, eng); err != nil {
			return 0, err
		}
		return time.Since(start), nil
	}

	var (
		hasTree, hasVM bool
		treeDur, vmDur time.Duration
		vmSpeedup      float64
		primaryDur     time.Duration
		workerResults  []benchWorkerEntry
	)

	runTree := *engine == "tree" || *engine == "all"
	runVM := *engine == "vm" || *engine == "all"

	if runTree {
		d, berr := measure("tree", 0)
		if berr != nil {
			emitErr(berr, g.Sources, *asJSON)
			return 1
		}
		hasTree = true
		treeDur = d
		primaryDur = d
	}
	if runVM {
		d, berr := measure("vm", 0)
		if berr != nil {
			emitErr(berr, g.Sources, *asJSON)
			return 1
		}
		hasVM = true
		vmDur = d
		if !hasTree {
			primaryDur = d
		}
	}
	if hasTree && hasVM && vmDur > 0 {
		vmSpeedup = float64(treeDur) / float64(vmDur)
	}

	// Optional worker scaling sweep.
	if len(workerList) > 0 {
		sweepEngine := *engine
		if sweepEngine == "all" {
			sweepEngine = "vm"
		}
		var baseDur time.Duration
		for i, w := range workerList {
			d, berr := measure(sweepEngine, w)
			if berr != nil {
				emitErr(berr, g.Sources, *asJSON)
				return 1
			}
			if i == 0 || w == 1 {
				if baseDur == 0 || w == 1 {
					baseDur = d
				}
			}
			entry := benchWorkerEntry{
				Engine:   sweepEngine,
				Workers:  w,
				TotalMS:  durMS(d),
				AvgRunMS: durMS(d) / float64(*runs),
			}
			workerResults = append(workerResults, entry)
		}
		if baseDur > 0 {
			for i := range workerResults {
				if workerResults[i].TotalMS > 0 {
					workerResults[i].Speedup = durMS(baseDur) / workerResults[i].TotalMS
				}
			}
		}
	}

	if *asJSON {
		out := map[string]any{
			"file":       file,
			"engine":     *engine,
			"runs":       *runs,
			"total_ms":   durMS(primaryDur),
			"avg_run_ms": durMS(primaryDur) / float64(*runs),
		}
		if hasTree {
			out["tree_ms"] = durMS(treeDur)
			out["tree_avg_ms"] = durMS(treeDur) / float64(*runs)
		}
		if hasVM {
			out["vm_ms"] = durMS(vmDur)
			out["vm_avg_ms"] = durMS(vmDur) / float64(*runs)
		}
		if hasTree && hasVM {
			out["vm_speedup"] = vmSpeedup
		}
		if len(workerResults) > 0 {
			out["workers"] = workerList
			out["worker_results"] = workerResults
		}
		writeJSON(out)
		return 0
	}

	fmt.Printf("bench %s (%d runs):\n", file, *runs)
	if hasTree {
		fmt.Printf("  tree: %.3f ms total (%.3f ms/run)\n", durMS(treeDur), durMS(treeDur)/float64(*runs))
	}
	if hasVM {
		fmt.Printf("  vm:   %.3f ms total (%.3f ms/run)\n", durMS(vmDur), durMS(vmDur)/float64(*runs))
	}
	if hasTree && hasVM {
		fmt.Printf("  vm speedup: %.2fx\n", vmSpeedup)
	}
	if len(workerResults) > 0 {
		fmt.Printf("  worker scaling (%s):\n", workerResults[0].Engine)
		for _, wr := range workerResults {
			fmt.Printf("    workers=%d: %.3f ms total (%.3f ms/run, %.2fx)\n", wr.Workers, wr.TotalMS, wr.AvgRunMS, wr.Speedup)
		}
	}
	return 0
}

// --- Engine & Cert Helpers ---

func validateEngine(engine string, allowAll bool) error {
	switch engine {
	case "vm", "tree":
		return nil
	case "all":
		if allowAll {
			return nil
		}
	}
	if allowAll {
		return fmt.Errorf("unknown engine %q (expected \"vm\", \"tree\", or \"all\")", engine)
	}
	return fmt.Errorf("unknown engine %q (expected \"vm\" or \"tree\")", engine)
}

func parseWorkersList(spec string) ([]int, error) {
	spec = strings.TrimSpace(spec)
	if spec == "" {
		return nil, nil
	}
	parts := strings.Split(spec, ",")
	out := make([]int, 0, len(parts))
	for _, p := range parts {
		p = strings.TrimSpace(p)
		w, err := strconv.Atoi(p)
		if err != nil || w <= 0 {
			return nil, fmt.Errorf("invalid --workers value %q (expected positive comma-separated ints, e.g. 1,4)", spec)
		}
		out = append(out, w)
	}
	return out, nil
}

func buildVMOptions(eopts eval.Options) vm.Options {
	domainCall, domainNode, domainArith := eval.NewVMDomainBridge(eopts)
	return vm.Options{
		MaxSteps:         eopts.MaxSteps,
		MaxDepth:         eopts.MaxDepth,
		RuntimeContracts: eopts.RuntimeContracts,
		Stdout:           eopts.Stdout,
		DomainCall:       domainCall,
		DomainNode:       domainNode,
		DomainArith:      domainArith,
	}
}

func runProgramWithEngine(prog *types.TypedProgram, opts eval.Options, engine string) (*eval.RunResult, error) {
	if engine == "vm" {
		vr, err := vm.Run(prog, buildVMOptions(opts))
		if vr == nil {
			return nil, err
		}
		return &eval.RunResult{
			Value:       vr.Value,
			Obligations: vr.Obligations,
			Meter:       vr.Meter,
		}, err
	}
	return eval.Run(prog, opts)
}

func runTestsWithEngine(prog *types.TypedProgram, opts eval.Options, engine string) (passed, failed int, err error) {
	if engine == "vm" {
		return vm.RunTests(prog, buildVMOptions(opts))
	}
	return eval.RunTests(prog, opts)
}

func runBenchWithEngine(prog *types.TypedProgram, opts eval.Options, runs int, engine string) error {
	if engine == "vm" {
		return vm.RunBench(prog, buildVMOptions(opts), runs)
	}
	return eval.RunBench(prog, opts, runs)
}

func durMS(d time.Duration) float64 {
	return float64(d.Microseconds()) / 1000.0
}

// --- General Helpers ---

func validateExecLimits(maxSteps int64, maxDepth int) error {
	if maxSteps <= 0 {
		return fmt.Errorf("--max-steps must be > 0, got %d", maxSteps)
	}
	if maxDepth <= 0 {
		return fmt.Errorf("--max-depth must be > 0, got %d", maxDepth)
	}
	return nil
}

func parseFlagsAndPositional(fs *flag.FlagSet, args []string) (string, error) {
	pos, err := parseFlagsAndMultiPositional(fs, args)
	if err != nil {
		return "", err
	}
	if len(pos) == 0 {
		return "", nil
	}
	return pos[0], nil
}

// parseFlagsAndMultiPositional allows flags both before and after positional arguments.
func parseFlagsAndMultiPositional(fs *flag.FlagSet, args []string) ([]string, error) {
	var flags, pos []string
	for i := 0; i < len(args); i++ {
		a := args[i]
		if a == "--" {
			pos = append(pos, args[i+1:]...)
			break
		}
		if strings.HasPrefix(a, "-") && a != "-" {
			flags = append(flags, a)
			name := strings.TrimLeft(a, "-")
			if !strings.Contains(name, "=") {
				if f := fs.Lookup(name); f != nil {
					if bf, ok := f.Value.(interface{ IsBoolFlag() bool }); !ok || !bf.IsBoolFlag() {
						if i+1 < len(args) {
							i++
							flags = append(flags, args[i])
						}
					}
				}
			}
		} else {
			pos = append(pos, a)
		}
	}
	if err := fs.Parse(flags); err != nil {
		return nil, err
	}
	return pos, nil
}

func collectNoeFiles(paths []string) ([]string, string, error) {
	seen := make(map[string]bool)
	var out []string
	for _, p := range paths {
		info, err := os.Stat(p)
		if err != nil {
			return nil, p, fmt.Errorf("cannot open %q: %w", p, err)
		}
		if !info.IsDir() {
			if !seen[p] {
				seen[p] = true
				out = append(out, p)
			}
			continue
		}
		_ = filepath.WalkDir(p, func(path string, d fs.DirEntry, err error) error {
			if err != nil || d.IsDir() {
				return nil
			}
			if strings.HasSuffix(path, ".noe") && !seen[path] {
				seen[path] = true
				out = append(out, path)
			}
			return nil
		})
	}
	sort.Strings(out)
	return out, "", nil
}

func sourceSHA256(g *loader.Graph) string {
	h := sha256.New()
	if g != nil {
		for _, p := range g.Order {
			h.Write([]byte(p))
			h.Write([]byte{0})
			h.Write([]byte(g.Sources[p]))
			h.Write([]byte{0})
		}
	}
	return hex.EncodeToString(h.Sum(nil))
}

func hasOnlyUnknown(b *diag.Bag) bool {
	if b == nil {
		return false
	}
	sawUnknown := false
	for _, d := range b.Items {
		if d.Severity != "error" {
			continue
		}
		if d.ProofStatus == string(kernel.StatusUnknown) || d.Code == "E_VC_UNPROVED" {
			sawUnknown = true
		} else {
			return false
		}
	}
	return sawUnknown
}

func emitDiags(b *diag.Bag, sources map[string]string, asJSON bool) {
	if asJSON {
		writeJSON(map[string]any{"status": "error", "diagnostics": b.Items})
		return
	}
	fmt.Fprintln(os.Stderr, b.Render(sources))
}

func emitErr(err error, sources map[string]string, asJSON bool) {
	if re, ok := err.(*diag.RuntimeError); ok {
		b := &diag.Bag{}
		b.Add(re.Diag)
		emitDiags(b, sources, asJSON)
		return
	}
	if asJSON {
		writeJSON(map[string]any{"status": "error", "error": err.Error()})
		return
	}
	fmt.Fprintf(os.Stderr, "error: %v\n", err)
}

func writeJSON(v any) {
	enc := json.NewEncoder(os.Stdout)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	_ = enc.Encode(v)
}

func writeJSONCompact(v any) {
	enc := json.NewEncoder(os.Stdout)
	enc.SetEscapeHTML(false)
	_ = enc.Encode(v)
}
