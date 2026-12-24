package main

import (
	"bytes"
	"context"
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"strconv"
	"strings"
	"time"

	"noether/internal/drat"
	"noether/internal/oracle"
	"noether/internal/sat"
)

// cmdOracle implements `noether oracle <list|solve|export-lean> [flags]`.
func cmdOracle(args []string) int {
	if len(args) == 0 {
		fmt.Fprintln(os.Stderr, "usage: noether oracle <list|solve|export-lean> [flags]")
		return 2
	}
	sub := args[0]
	rest := args[1:]
	switch sub {
	case "list":
		return cmdOracleList(rest)
	case "solve":
		return cmdOracleSolve(rest)
	case "export-lean":
		return cmdOracleExportLean(rest)
	default:
		fmt.Fprintf(os.Stderr, "unknown oracle subcommand %q (expected list, solve, or export-lean)\n", sub)
		return 2
	}
}

func cmdOracleList(args []string) int {
	fs := flag.NewFlagSet("oracle list", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	asJSON := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	tools := oracle.DetectAll()
	if *asJSON {
		enc := json.NewEncoder(os.Stdout)
		enc.SetIndent("", "  ")
		_ = enc.Encode(tools)
		return 0
	}
	fmt.Printf("%-14s %-18s %-10s %s\n", "TOOL", "ROLE", "STATUS", "PATH")
	for _, t := range tools {
		status := "missing"
		if t.Available {
			status = "available"
		}
		fmt.Printf("%-14s %-18s %-10s %s\n", t.Name, t.Role, status, t.Path)
	}
	return 0
}

func cmdOracleSolve(args []string) int {
	fs := flag.NewFlagSet("oracle solve", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	backend := fs.String("backend", "auto", "SAT backend: auto, builtin, cadical, kissat, minisat, or path")
	crossCheck := fs.Bool("cross-check", false, "also cross-check UNSAT DRAT proof with cake_lpr or drat-trim if installed")
	allowFactor := fs.Bool("allow-factor", false, "allow kissat --factor=true (extension vars verified via cake_lpr/drat-trim)")
	timeoutSec := fs.Int("timeout", 60, "timeout in seconds")
	keepDir := fs.String("work-dir", "", "optional directory to retain emitted proof.drat")
	asJSON := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if fs.NArg() != 1 {
		fmt.Fprintln(os.Stderr, "usage: noether oracle solve [--backend=auto|builtin|cadical|kissat|minisat] [--cross-check] [--timeout=60] [--work-dir=dir] [--json] <file.cnf>")
		return 2
	}
	dimacsPath := fs.Arg(0)
	name, binPath, err := oracle.ResolveSATBackend(*backend)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}

	if name == "builtin" {
		raw, err := os.ReadFile(dimacsPath)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error: read %s: %v\n", dimacsPath, err)
			return 1
		}
		nv, rawClauses, err := drat.ParseDIMACS(bytes.NewReader(raw), drat.Options{})
		if err != nil {
			fmt.Fprintf(os.Stderr, "error: parse %s: %v\n", dimacsPath, err)
			return 1
		}
		cnf, err := readDIMACSAsSAT(dimacsPath)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error: %v\n", err)
			return 1
		}
		ctx, cancel := context.WithTimeout(context.Background(), time.Duration(*timeoutSec)*time.Second)
		defer cancel()
		start := time.Now()
		res := sat.SolveWithOptions(cnf, nil, sat.SolveOptions{
			Mode:         "v3",
			EmitProof:    true,
			EmitDRAT:     true,
			Restart:      "luby",
			MaxConflicts: 500000,
			Ctx:          ctx,
		})
		elapsed := time.Since(start)
		out := oracle.SATResult{
			Backend:       "builtin",
			Status:        "UNKNOWN",
			VerifiedByTCB: false,
			Elapsed:       elapsed,
		}
		if res.Status == "SAT" {
			out.Status = "SAT"
			out.Model = res.Model
			if err := drat.VerifyModel(nv, rawClauses, res.Model); err == nil {
				out.VerifiedByTCB = true
				out.VerifyDetail = fmt.Sprintf("all %d clauses verified by internal/drat", len(rawClauses))
			} else {
				out.VerifyDetail = err.Error()
			}
		} else if res.Status == "UNSAT" && len(res.DRATTrace) > 0 {
			out.Status = "UNSAT"
			if vr, err := drat.Verify(nv, rawClauses, res.DRATTrace, drat.Options{}); err == nil && vr.Valid {
				out.VerifiedByTCB = true
				out.RUPSteps = vr.RUPSteps
				out.RATSteps = vr.RATSteps
				out.DelSteps = vr.DelSteps
				out.VerifyDetail = fmt.Sprintf("DRAT verified by internal/drat (rup=%d rat=%d del=%d)", vr.RUPSteps, vr.RATSteps, vr.DelSteps)
			} else if err != nil {
				out.VerifyDetail = err.Error()
			}
		}
		printOracleResult(&out, *asJSON)
		if !out.VerifiedByTCB {
			return 1
		}
		return 0
	}

	ctx := context.Background()
	res, err := oracle.RunExternalSAT(ctx, binPath, name, dimacsPath, oracle.SATOptions{
		Timeout:     time.Duration(*timeoutSec) * time.Second,
		CrossCheck:  *crossCheck,
		AllowFactor: *allowFactor,
		WorkDir:     *keepDir,
	})
	if res != nil {
		printOracleResult(res, *asJSON)
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 1
	}
	if !res.VerifiedByTCB {
		return 1
	}
	return 0
}

func printOracleResult(res *oracle.SATResult, asJSON bool) {
	if asJSON {
		enc := json.NewEncoder(os.Stdout)
		enc.SetIndent("", "  ")
		_ = enc.Encode(res)
		return
	}
	fmt.Printf("backend=%s status=%s verified_by_tcb=%v elapsed_ms=%.3f",
		res.Backend, res.Status, res.VerifiedByTCB, float64(res.Elapsed)/float64(time.Millisecond))
	if res.RUPSteps > 0 || res.RATSteps > 0 {
		fmt.Printf(" rup=%d rat=%d del=%d", res.RUPSteps, res.RATSteps, res.DelSteps)
	}
	if res.VerifyDetail != "" {
		fmt.Printf(" | %s", res.VerifyDetail)
	}
	if res.CrossChecker != "" {
		fmt.Printf(" | cross_check(%s)=%v (%s)", res.CrossChecker, res.CrossCheckOK, res.CrossCheckMsg)
	}
	fmt.Println()
}

func cmdOracleExportLean(args []string) int {
	fs := flag.NewFlagSet("oracle export-lean", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	modelPath := fs.String("model", "", "path to model JSON (boolean array from Noether discovery/SAT run)")
	colors := fs.Int("colors", 3, "number of colors R")
	n := fs.Int("n", 0, "domain size N ({1..N})")
	eqStr := fs.String("eq", "1,1,1,0", "equation coefficients A,B,C,Offset for A*x + B*y + Offset = C*z")
	distinct := fs.Bool("distinct", true, "require x, y, z pairwise distinct")
	name := fs.String("name", "noether_rado_witness", "Lean 4 definition/theorem prefix")
	outPath := fs.String("out", "", "output .lean file path (defaults to stdout)")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if *modelPath == "" || *n <= 0 {
		fmt.Fprintln(os.Stderr, "usage: noether oracle export-lean --model=<model.json> --n=<N> [--colors=3] [--eq=A,B,C,Offset] [--distinct=true] [--name=ident] [--out=file.lean]")
		return 2
	}
	parts := strings.Split(*eqStr, ",")
	if len(parts) != 4 {
		fmt.Fprintf(os.Stderr, "error: --eq must be A,B,C,Offset (got %q)\n", *eqStr)
		return 2
	}
	var coeffs [4]int
	for i, p := range parts {
		v, err := strconv.Atoi(strings.TrimSpace(p))
		if err != nil {
			fmt.Fprintf(os.Stderr, "error: invalid --eq integer %q: %v\n", p, err)
			return 2
		}
		coeffs[i] = v
	}
	raw, err := os.ReadFile(*modelPath)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: read model %q: %v\n", *modelPath, err)
		return 1
	}
	var model []bool
	if err := json.Unmarshal(raw, &model); err != nil {
		var wrapped struct {
			Model []bool `json:"model"`
		}
		if err2 := json.Unmarshal(raw, &wrapped); err2 != nil || len(wrapped.Model) == 0 {
			fmt.Fprintf(os.Stderr, "error: parse model JSON (expected []bool or {\"model\": []bool}): %v\n", err)
			return 1
		}
		model = wrapped.Model
	}
	if len(model) < (*n)*(*colors) {
		fmt.Fprintf(os.Stderr, "error: model has %d vars, need at least N*R = %d\n", len(model), (*n)*(*colors))
		return 1
	}
	coloring := make([]int, *n)
	for i := 0; i < *n; i++ {
		found := -1
		for c := 0; c < *colors; c++ {
			if model[i*(*colors)+c] {
				found = c
				break
			}
		}
		if found < 0 {
			fmt.Fprintf(os.Stderr, "error: integer %d has no color assigned in model\n", i+1)
			return 1
		}
		coloring[i] = found
	}
	leanSrc, err := oracle.ExportLean4Rado(oracle.RadoWitnessSpec{
		Name:      *name,
		NumColors: *colors,
		N:         *n,
		A:         coeffs[0],
		B:         coeffs[1],
		C:         coeffs[2],
		Offset:    coeffs[3],
		Distinct:  *distinct,
		Coloring:  coloring,
	})
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 1
	}
	if *outPath == "" {
		_, _ = os.Stdout.WriteString(leanSrc)
		return 0
	}
	if err := os.WriteFile(*outPath, []byte(leanSrc), 0o644); err != nil {
		fmt.Fprintf(os.Stderr, "error: write %q: %v\n", *outPath, err)
		return 1
	}
	fmt.Printf("EXPORTED %s (verified valid coloring for %d*x + %d*y + %d = %d*z on {1..%d})\n",
		*outPath, coeffs[0], coeffs[1], coeffs[3], coeffs[2], *n)
	return 0
}
