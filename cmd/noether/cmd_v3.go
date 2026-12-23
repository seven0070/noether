package main

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"time"

	"noether/internal/aibridge"
	"noether/internal/diag"
	"noether/internal/drat"
	"noether/internal/kernel"
	"noether/internal/sat"
	"noether/internal/sat/rup"
)

// --- verify-ai ---

func cmdVerifyAI(args []string) int {
	fs := flag.NewFlagSet("verify-ai", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	mode := fs.String("mode", "auto", "protocol mode: auto, json, ndjson, or rpc")
	file := fs.String("file", "", "input file path (defaults to stdin)")
	worker := fs.Bool("worker", false, "run isolated subprocess worker mode")
	allowImport := fs.String("allow-import", "", "comma-separated directories allowed for import")
	engine := fs.String("engine", defaultEngine, "execution engine: vm or tree")
	demoLoop := fs.Bool("demo-loop", false, "run deterministic offline conjecture-verify-repair loop")
	swarm := fs.Bool("swarm", false, "run a verified planner/proposer/verifier/repairer/assessor session")
	batch := fs.Bool("batch", false, "verify independent NDJSON requests, optionally in parallel")
	maxTurns := fs.Int("max-turns", aibridge.DefaultSwarmMaxTurns, "maximum verified turns for --swarm")
	workers := fs.Int("workers", 1, "parallel workers for --batch")
	tracePath := fs.String("trace", "", "write --swarm audit events as JSON Lines")
	asJSON := fs.Bool("json", false, "emit structured JSON output for --demo-loop or --swarm")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if fs.NArg() != 0 {
		fmt.Fprintf(os.Stderr, "usage: noether verify-ai [--mode=auto|json|ndjson|rpc] [--file=<p>] [--worker] [--allow-import=<dirs>] [--engine=vm|tree] [--demo-loop] [--swarm] [--batch] [--max-turns=N] [--workers=N] [--trace=<p>] [--json]\n")
		return 2
	}
	if (*demoLoop && *swarm) || (*demoLoop && *batch) || (*swarm && *batch) {
		fmt.Fprintln(os.Stderr, "error: use only one of --demo-loop, --swarm, or --batch")
		return 2
	}
	if *swarm {
		if *maxTurns < 1 || *maxTurns > aibridge.DefaultSwarmMaxTurns {
			fmt.Fprintf(os.Stderr, "error: --max-turns must be between 1 and %d\n", aibridge.DefaultSwarmMaxTurns)
			return 2
		}
		if *file != "" {
			fmt.Fprintln(os.Stderr, "error: --swarm uses the offline proposer and does not read --file")
			return 2
		}
	} else if *maxTurns != aibridge.DefaultSwarmMaxTurns || *tracePath != "" {
		fmt.Fprintln(os.Stderr, "error: --max-turns and --trace apply only to --swarm")
		return 2
	}
	if *batch {
		if *workers < 1 || *workers > aibridge.MaxSwarmWorkers {
			fmt.Fprintf(os.Stderr, "error: --workers must be between 1 and %d\n", aibridge.MaxSwarmWorkers)
			return 2
		}
	} else if *workers != 1 {
		fmt.Fprintln(os.Stderr, "error: --workers applies only to --batch")
		return 2
	}
	if err := validateEngine(*engine, false); err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}
	switch *mode {
	case "auto", "json", "ndjson", "rpc":
	default:
		fmt.Fprintf(os.Stderr, "error: invalid --mode %q (expected auto, json, ndjson, or rpc)\n", *mode)
		return 2
	}

	opts := aibridge.VerifyOptions{
		Engine:          *engine,
		AllowImportDirs: splitCSVStrings(*allowImport),
	}

	if *swarm {
		return runVerifyAISwarm(opts, *maxTurns, *tracePath, *asJSON || *mode == "json")
	}
	if *batch {
		return runVerifyAIBatch(*file, opts, *workers)
	}

	if *demoLoop {
		steps, err := aibridge.RunConjectureLoop(aibridge.NewOfflineProposer(), opts)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error: demo-loop failed: %v\n", err)
			return 1
		}
		if *asJSON || *mode == "json" {
			writeJSON(map[string]any{
				"mode":  "demo-loop",
				"steps": steps,
			})
			return 0
		}
		for _, st := range steps {
			fmt.Printf("[%d] %s status=%s cert_valid=%t tcb_verified=%t wall_ms=%.3f steps=%d\n",
				st.Iteration, st.Request.ID, st.Response.Status,
				st.Response.CertValid, st.Response.TCBVerified,
				st.Response.Metrics.WallMS, st.Response.Metrics.Steps)
			if len(st.Response.Counterexample) > 0 {
				fmt.Printf("    counterexample=%v\n", st.Response.Counterexample)
			}
			for _, d := range st.Response.Diagnostics {
				fmt.Printf("    diag[%s]: %s\n", d.Code, d.Message)
			}
			for _, h := range st.Response.RepairHints {
				fmt.Printf("    hint: %s\n", h)
			}
		}
		return 0
	}

	var in io.Reader = os.Stdin
	if *file != "" {
		f, err := os.Open(*file)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error opening %q: %v\n", *file, err)
			return 1
		}
		defer f.Close()
		in = f
	}

	if *worker {
		return aibridge.RunWorkerMain(in, os.Stdout, opts)
	}

	switch *mode {
	case "ndjson":
		if err := aibridge.ServeNDJSON(in, os.Stdout, opts); err != nil {
			fmt.Fprintf(os.Stderr, "error: %v\n", err)
			return 1
		}
		return 0
	case "rpc":
		if err := aibridge.ServeRPC(in, os.Stdout, opts); err != nil {
			fmt.Fprintf(os.Stderr, "error: %v\n", err)
			return 1
		}
		return 0
	case "json":
		return runVerifyAIJSON(in, opts)
	case "auto":
		return runVerifyAIAuto(in, opts)
	}
	return 2
}

func runVerifyAISwarm(opts aibridge.VerifyOptions, maxTurns int, tracePath string, asJSON bool) int {
	var trace *os.File
	if tracePath != "" {
		f, err := os.Create(tracePath)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error creating trace %q: %v\n", tracePath, err)
			return 1
		}
		defer f.Close()
		trace = f
	}
	session, err := aibridge.RunSwarm(aibridge.NewOfflineProposer(), aibridge.SwarmOptions{
		Verify:   opts,
		MaxTurns: maxTurns,
		Trace:    trace,
	})
	if asJSON {
		writeJSON(session)
	} else {
		fmt.Printf("swarm halt=%s honest=%t turns=%d steps=%d wall_ms=%.3f\n",
			session.Halt, session.Honest, len(session.Turns), session.Meter.Steps, session.Meter.WallMS)
		for _, turn := range session.Turns {
			fmt.Printf("[%d] %s status=%s accepted=%t tcb_verified=%t repaired=%t\n",
				turn.Iteration, turn.Request.ID, turn.Response.Status,
				turn.Assessment.Accepted, turn.Response.TCBVerified, turn.Repaired)
		}
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: swarm failed: %v\n", err)
		return 1
	}
	return 0
}

func runVerifyAIBatch(file string, opts aibridge.VerifyOptions, workers int) int {
	var in io.Reader = os.Stdin
	if file != "" {
		f, err := os.Open(file)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error opening %q: %v\n", file, err)
			return 1
		}
		defer f.Close()
		in = f
	}
	reqs, invalid, err := aibridge.ReadNDJSONRequests(in)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 1
	}
	verified := aibridge.VerifyIndependent(reqs, opts, workers)
	out := make([]aibridge.Response, 0, len(verified)+len(invalid))
	vi := 0
	for _, slot := range invalid {
		if slot != nil {
			out = append(out, *slot)
			continue
		}
		out = append(out, verified[vi])
		vi++
	}
	for _, resp := range out {
		if err := json.NewEncoder(os.Stdout).Encode(resp); err != nil {
			fmt.Fprintf(os.Stderr, "error: %v\n", err)
			return 1
		}
	}
	return 0
}

func runVerifyAIJSON(in io.Reader, opts aibridge.VerifyOptions) int {
	const maxRead = aibridge.MaxRequestBytes + 1
	data, err := io.ReadAll(io.LimitReader(in, maxRead))
	if err != nil {
		fmt.Fprintf(os.Stderr, "error reading input: %v\n", err)
		return 1
	}
	if len(data) > aibridge.MaxRequestBytes {
		resp := aibridge.Response{
			Status: "INVALID",
			Diagnostics: []diag.Diagnostic{{
				Code:     "E_INVALID_REQUEST",
				Severity: "error",
				Message:  fmt.Sprintf("request exceeds maximum size of %d bytes", aibridge.MaxRequestBytes),
			}},
			Metrics: aibridge.Metrics{Engine: opts.Engine},
		}
		resp.RepairHints = aibridge.RepairHints(resp.Diagnostics, resp.Status)
		writeJSONCompact(resp)
		return 0
	}
	req, derr := aibridge.DecodeStrictRequest(bytes.TrimSpace(data))
	if derr != nil {
		resp := aibridge.Response{
			Status: "INVALID",
			Diagnostics: []diag.Diagnostic{{
				Code:     "E_INVALID_REQUEST",
				Severity: "error",
				Message:  derr.Error(),
			}},
			Metrics: aibridge.Metrics{Engine: opts.Engine},
		}
		resp.RepairHints = aibridge.RepairHints(resp.Diagnostics, resp.Status)
		writeJSONCompact(resp)
		return 0
	}
	resp := aibridge.VerifyRequest(req, opts)
	writeJSONCompact(resp)
	return 0
}

func isJSONRPCObject(data []byte) bool {
	if len(data) == 0 {
		return false
	}
	var obj map[string]json.RawMessage
	dec := json.NewDecoder(bytes.NewReader(data))
	if err := dec.Decode(&obj); err != nil || obj == nil {
		return false
	}
	if _, err := dec.Token(); err != io.EOF {
		return false
	}
	_, ok := obj["jsonrpc"]
	return ok
}

func runVerifyAIAuto(in io.Reader, opts aibridge.VerifyOptions) int {
	const maxRead = 8 << 20 // allow multi-line NDJSON/RPC streams up to 8 MiB in auto mode
	data, err := io.ReadAll(io.LimitReader(in, maxRead))
	if err != nil {
		fmt.Fprintf(os.Stderr, "error reading input: %v\n", err)
		return 1
	}
	trimmed := bytes.TrimSpace(data)
	if len(trimmed) == 0 {
		return 0
	}

	// Try decoding as a single JSON object first (handles pretty-printed multi-line requests).
	var topObj map[string]json.RawMessage
	dec := json.NewDecoder(bytes.NewReader(trimmed))
	if derr := dec.Decode(&topObj); derr == nil && topObj != nil {
		if _, trailErr := dec.Token(); trailErr == io.EOF {
			if _, hasRPC := topObj["jsonrpc"]; hasRPC {
				var compact bytes.Buffer
				if cerr := json.Compact(&compact, trimmed); cerr == nil {
					compact.WriteByte('\n')
					if err := aibridge.ServeRPC(&compact, os.Stdout, opts); err != nil {
						fmt.Fprintf(os.Stderr, "error: %v\n", err)
						return 1
					}
					return 0
				}
			}
			return runVerifyAIJSON(bytes.NewReader(trimmed), opts)
		}
	}

	var firstLine []byte
	nonEmptyLines := 0
	for _, line := range bytes.Split(trimmed, []byte{'\n'}) {
		lt := bytes.TrimSpace(line)
		if len(lt) > 0 {
			if firstLine == nil {
				firstLine = lt
			}
			nonEmptyLines++
		}
	}
	if isJSONRPCObject(firstLine) {
		if err := aibridge.ServeRPC(bytes.NewReader(data), os.Stdout, opts); err != nil {
			fmt.Fprintf(os.Stderr, "error: %v\n", err)
			return 1
		}
		return 0
	}
	if nonEmptyLines > 1 {
		if err := aibridge.ServeNDJSON(bytes.NewReader(data), os.Stdout, opts); err != nil {
			fmt.Fprintf(os.Stderr, "error: %v\n", err)
			return 1
		}
		return 0
	}
	return runVerifyAIJSON(bytes.NewReader(trimmed), opts)
}

func splitCSVStrings(spec string) []string {
	spec = strings.TrimSpace(spec)
	if spec == "" {
		return nil
	}
	parts := strings.Split(spec, ",")
	var out []string
	for _, p := range parts {
		p = strings.TrimSpace(p)
		if p != "" {
			out = append(out, p)
		}
	}
	return out
}

// --- export-cnf ---

func cmdExportCNF(args []string) int {
	fs := flag.NewFlagSet("export-cnf", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	kind := fs.String("kind", "", "encoder kind: php, schur, rado, vdw, vdw_asym, or ramsey")
	outPath := fs.String("out", "", "output DIMACS CNF path (or '-' for stdout)")
	n := fs.Int("n", 0, "domain size / pigeons / vertices")
	m := fs.Int("m", 0, "number of holes (php)")
	colors := fs.Int("colors", 2, "number of colors (schur, rado, vdw)")
	r := fs.Int("r", 3, "first clique size (ramsey)")
	s := fs.Int("s", 3, "second clique size (ramsey)")
	a := fs.Int("a", 1, "coefficient a in a*x + b*y + d = c*z (rado)")
	b := fs.Int("b", 1, "coefficient b in a*x + b*y + d = c*z (rado)")
	c := fs.Int("c", 1, "coefficient c in a*x + b*y + d = c*z (rado)")
	d := fs.Int("d", 0, "offset d in a*x + b*y + d = c*z (rado)")
	k := fs.Int("k", 3, "arithmetic progression length (vdw)")
	ksSpec := fs.String("ks", "", "comma-separated AP lengths per color (vdw_asym)")
	weak := fs.Bool("weak", false, "require pairwise distinct x,y,z (schur)")
	distinct := fs.Bool("distinct", false, "require pairwise distinct x,y,z (rado)")
	wlogFirstZero := fs.Bool("wlog-first-zero", false, "append WLOG color(1)=0 symmetry-breaking unit clause")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if fs.NArg() != 0 || *kind == "" || *outPath == "" {
		fmt.Fprintln(os.Stderr, "usage: noether export-cnf --kind=<php|schur|rado|vdw|vdw_asym|ramsey> [params...] --out=<path.cnf>")
		return 2
	}

	var (
		cnf     sat.CNF
		comment string
		err     error
	)
	switch *kind {
	case "php":
		if *n <= 0 || *m < 0 {
			fmt.Fprintln(os.Stderr, "error: php requires --n > 0 and --m >= 0")
			return 2
		}
		cnf = sat.PHP(*n, *m)
		comment = fmt.Sprintf("PHP(%d, %d)", *n, *m)
	case "schur":
		if *n < 0 || *colors <= 0 {
			fmt.Fprintln(os.Stderr, "error: schur requires --n >= 0 and --colors > 0")
			return 2
		}
		cnf, err = sat.GeneralizedRadoCNF(*n, *colors, 1, 1, 1, 0, *weak, *wlogFirstZero)
		comment = fmt.Sprintf("Schur(n=%d, colors=%d, weak=%t, wlog_first_zero=%t)", *n, *colors, *weak, *wlogFirstZero)
	case "rado":
		if *n < 0 || *colors <= 0 {
			fmt.Fprintln(os.Stderr, "error: rado requires --n >= 0 and --colors > 0")
			return 2
		}
		cnf, err = sat.GeneralizedRadoCNF(*n, *colors, *a, *b, *c, *d, *distinct, *wlogFirstZero)
		comment = fmt.Sprintf("Rado(n=%d, colors=%d, %dx+%dy+%d=%dz, distinct=%t, wlog_first_zero=%t)", *n, *colors, *a, *b, *d, *c, *distinct, *wlogFirstZero)
	case "vdw":
		if *n < 0 || *colors <= 0 || *k <= 0 {
			fmt.Fprintln(os.Stderr, "error: vdw requires --n >= 0, --colors > 0, --k > 0")
			return 2
		}
		cnf = sat.VanDerWaerdenCNF(*n, *colors, *k)
		comment = fmt.Sprintf("VdW(n=%d, colors=%d, k=%d)", *n, *colors, *k)
	case "vdw_asym":
		ks, kerr := parseIntCSV(*ksSpec)
		if kerr != nil || len(ks) == 0 {
			fmt.Fprintf(os.Stderr, "error: vdw_asym requires valid --ks (e.g. --ks=3,6)\n")
			return 2
		}
		cnf = sat.VanDerWaerdenAsymCNF(*n, ks)
		comment = fmt.Sprintf("VdWAsym(n=%d, ks=%v)", *n, ks)
	case "ramsey":
		if *n <= 0 || *r <= 0 || *s <= 0 {
			fmt.Fprintln(os.Stderr, "error: ramsey requires --n > 0, --r > 0, --s > 0")
			return 2
		}
		cnf, _ = sat.RamseyCNF(*n, *r, *s)
		comment = fmt.Sprintf("Ramsey(n=%d, r=%d, s=%d)", *n, *r, *s)
	default:
		fmt.Fprintf(os.Stderr, "error: unknown --kind %q (expected php, schur, rado, vdw, vdw_asym, or ramsey)\n", *kind)
		return 2
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 1
	}

	dimacs := "c " + comment + "\n"
	if *wlogFirstZero && (*kind == "schur" || *kind == "rado") {
		dimacs += "c proof_mode=sym_broken_wlog (WLOG color(1)=0 by color-permutation symmetry)\n"
	}
	dimacs += sat.FormatDIMACS(cnf)

	if *outPath == "-" {
		_, werr := io.WriteString(os.Stdout, dimacs)
		if werr != nil {
			fmt.Fprintf(os.Stderr, "error writing stdout: %v\n", werr)
			return 1
		}
		return 0
	}
	if dir := filepath.Dir(*outPath); dir != "" && dir != "." {
		if merr := os.MkdirAll(dir, 0o755); merr != nil {
			fmt.Fprintf(os.Stderr, "error creating dir %q: %v\n", dir, merr)
			return 1
		}
	}
	if werr := os.WriteFile(*outPath, []byte(dimacs), 0o644); werr != nil {
		fmt.Fprintf(os.Stderr, "error writing %q: %v\n", *outPath, werr)
		return 1
	}
	fmt.Fprintf(os.Stderr, "exported %s (%d vars, %d clauses) -> %s\n", comment, cnf.NumVars, len(cnf.Clauses), *outPath)
	return 0
}

func parseIntCSV(spec string) ([]int, error) {
	spec = strings.TrimSpace(spec)
	if spec == "" {
		return nil, fmt.Errorf("empty list")
	}
	parts := strings.Split(spec, ",")
	out := make([]int, 0, len(parts))
	for _, p := range parts {
		p = strings.TrimSpace(p)
		v, err := strconv.Atoi(p)
		if err != nil || v <= 0 {
			return nil, fmt.Errorf("invalid positive int %q", p)
		}
		out = append(out, v)
	}
	return out, nil
}

// --- solve-dimacs ---

type solveDIMACSReport struct {
	Status       string  `json:"status"`
	Mode         string  `json:"mode"`
	File         string  `json:"file"`
	NumVars      int     `json:"num_vars"`
	NumClauses   int     `json:"num_clauses"`
	WallMS       float64 `json:"wall_ms"`
	Decisions    int64   `json:"decisions"`
	Conflicts    int64   `json:"conflicts"`
	Propagates   int64   `json:"propagates"`
	Restarts     int64   `json:"restarts"`
	Learned      int64   `json:"learned"`
	Deleted      int64   `json:"deleted"`
	Glue         int64   `json:"glue"`
	PeakHeap     uint64  `json:"peak_heap_bytes"`
	ProofClauses int     `json:"proof_clauses"`
	DRATBytes    int     `json:"drat_bytes"`
	ProofMode    string  `json:"proof_mode"`
	CubesTotal   int     `json:"cubes_total"`
	CubesSolved  int     `json:"cubes_solved"`
	DRATPath     string  `json:"drat_path,omitempty"`
	ModelPath    string  `json:"model_path,omitempty"`
}

func cmdSolveDIMACS(args []string) int {
	fs := flag.NewFlagSet("solve-dimacs", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	mode := fs.String("mode", "v3", "solver mode: v2, v3, or cnc")
	workers := fs.Int("workers", runtime.GOMAXPROCS(0), "parallel worker count for cnc")
	depth := fs.Int("depth", 3, "cube tree depth for cnc")
	restart := fs.String("restart", "", "restart policy: glucose or luby")
	dratPath := fs.String("drat", "", "write ASCII DRAT proof to path (for UNSAT)")
	modelPath := fs.String("model", "", "write strict model JSON to path (for SAT)")
	asJSON := fs.Bool("json", false, "emit structured JSON stats")
	maxConflicts := fs.Int64("max-conflicts", 0, "conflict limit (0 = unlimited)")
	timeoutSec := fs.Float64("timeout", 0, "wall-clock timeout in seconds (0 = unlimited)")
	file, err := parseFlagsAndPositional(fs, args)
	if err != nil || file == "" {
		fmt.Fprintln(os.Stderr, "usage: noether solve-dimacs [--mode=v2|v3|cnc] [--workers=N] [--depth=D] [--restart=glucose|luby] [--drat=<p>] [--model=<p>] [--json] [--max-conflicts=N] [--timeout=S] <file.cnf>")
		return 2
	}
	switch *mode {
	case "v2", "v3", "cnc":
	default:
		fmt.Fprintf(os.Stderr, "error: invalid --mode %q (expected v2, v3, or cnc)\n", *mode)
		return 2
	}
	if *restart != "" && *restart != "glucose" && *restart != "luby" {
		fmt.Fprintf(os.Stderr, "error: invalid --restart %q (expected glucose or luby)\n", *restart)
		return 2
	}
	if *workers <= 0 {
		*workers = 1
	}
	if *depth < 0 {
		fmt.Fprintf(os.Stderr, "error: --depth must be >= 0\n")
		return 2
	}
	if *maxConflicts < 0 {
		fmt.Fprintf(os.Stderr, "error: --max-conflicts must be >= 0\n")
		return 2
	}
	if *timeoutSec < 0 {
		fmt.Fprintf(os.Stderr, "error: --timeout must be >= 0\n")
		return 2
	}

	cnf, err := readDIMACSAsSAT(file)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}

	ctx := context.Background()
	var cancel context.CancelFunc
	if *timeoutSec > 0 {
		ctx, cancel = context.WithTimeout(ctx, time.Duration(*timeoutSec*float64(time.Second)))
		defer cancel()
	}

	needDRAT := *dratPath != ""
	sopts := sat.SolveOptions{
		Mode:         *mode,
		EmitProof:    needDRAT,
		EmitDRAT:     needDRAT,
		Restart:      *restart,
		MaxConflicts: *maxConflicts,
		Ctx:          ctx,
	}
	if *mode == "cnc" {
		sopts.Mode = "v3"
	}

	start := time.Now()
	var res sat.Result
	if *mode == "cnc" {
		res = sat.SolveParallelCnC(cnf, sat.CnCOptions{
			Depth:     *depth,
			Workers:   *workers,
			ProofMode: sat.ProofModeRaw,
			Solve:     sopts,
			Ctx:       ctx,
		})
	} else {
		res = sat.SolveWithOptions(cnf, nil, sopts)
	}
	wallMS := durMS(time.Since(start))

	proofMode := string(res.ProofMode)
	if proofMode == "" {
		proofMode = string(sat.ProofModeRaw)
	}

	rep := solveDIMACSReport{
		Status:       res.Status,
		Mode:         *mode,
		File:         file,
		NumVars:      cnf.NumVars,
		NumClauses:   len(cnf.Clauses),
		WallMS:       wallMS,
		Decisions:    res.Decisions,
		Conflicts:    res.Conflicts,
		Propagates:   res.Propagates,
		Restarts:     res.Restarts,
		Learned:      res.LearnedClauses,
		Deleted:      res.DeletedClauses,
		Glue:         res.GlueClauses,
		PeakHeap:     res.PeakHeapBytes,
		ProofClauses: len(res.DRATTrace),
		ProofMode:    proofMode,
		CubesTotal:   res.CubesTotal,
		CubesSolved:  res.CubesSolved,
	}
	if rep.ProofClauses == 0 {
		rep.ProofClauses = len(res.RUPTrace)
	}

	if res.Status == "UNSAT" && *dratPath != "" {
		dratText := drat.FormatDRAT(res.DRATTrace)
		rep.DRATBytes = len(dratText)
		if werr := writeFileAtomicDirs(*dratPath, []byte(dratText)); werr != nil {
			fmt.Fprintf(os.Stderr, "error writing drat %q: %v\n", *dratPath, werr)
			return 1
		}
		rep.DRATPath = *dratPath
	}

	if res.Status == "SAT" && *modelPath != "" {
		if werr := writeStrictModelJSON(*modelPath, res.Model); werr != nil {
			fmt.Fprintf(os.Stderr, "error writing model %q: %v\n", *modelPath, werr)
			return 1
		}
		rep.ModelPath = *modelPath
	}

	if *asJSON {
		writeJSON(rep)
	} else {
		fmt.Printf("status=%s mode=%s vars=%d clauses=%d wall_ms=%.3f decisions=%d conflicts=%d restarts=%d learned=%d deleted=%d glue=%d proof_clauses=%d proof_mode=%s cubes=%d/%d\n",
			rep.Status, rep.Mode, rep.NumVars, rep.NumClauses, rep.WallMS,
			rep.Decisions, rep.Conflicts, rep.Restarts, rep.Learned, rep.Deleted, rep.Glue,
			rep.ProofClauses, rep.ProofMode, rep.CubesSolved, rep.CubesTotal)
	}

	if res.Status == "SAT" || res.Status == "UNSAT" {
		return 0
	}
	return 1
}

func readDIMACSAsSAT(path string) (sat.CNF, error) {
	f, err := os.Open(path)
	if err != nil {
		return sat.CNF{}, fmt.Errorf("open dimacs %q: %w", path, err)
	}
	defer f.Close()
	numVars, rawClauses, err := drat.ParseDIMACS(f, drat.Options{})
	if err != nil {
		return sat.CNF{}, fmt.Errorf("parse dimacs %q: %w", path, err)
	}
	clauses := make([]rup.Clause, len(rawClauses))
	for i, c := range rawClauses {
		clauses[i] = rup.Clause(c)
	}
	return sat.CNF{NumVars: numVars, Clauses: clauses}, nil
}

func writeStrictModelJSON(path string, model []bool) error {
	if model == nil {
		model = []bool{}
	}
	payload := struct {
		Model []bool `json:"model"`
	}{Model: model}
	data, err := json.MarshalIndent(payload, "", "  ")
	if err != nil {
		return err
	}
	data = append(data, '\n')
	return writeFileAtomicDirs(path, data)
}

func writeFileAtomicDirs(path string, data []byte) error {
	if dir := filepath.Dir(path); dir != "" && dir != "." {
		if err := os.MkdirAll(dir, 0o755); err != nil {
			return err
		}
	}
	return os.WriteFile(path, data, 0o644)
}

// --- discover ---

type discoverySpec struct {
	ID           string
	Track        string // "track_a" | "track_b" | "track_c"
	Family       string
	Params       string
	Kind         string // "rado" | "vdw_asym"
	Colors       int
	A, B, C, D   int
	Distinct     bool
	Ks           []int
	ExpectedM    int
	LitStatus    string
	LitRef       string
	AllowWlogSym bool
}

type discoveryEntry struct {
	ID                      string  `json:"id"`
	Family                  string  `json:"family"`
	Params                  string  `json:"params"`
	N                       int     `json:"n"`
	Verdict                 string  `json:"verdict"`
	Status                  string  `json:"status"`
	SolveMS                 float64 `json:"solve_ms"`
	VerifyMS                float64 `json:"verify_ms"`
	RUPClauses              int     `json:"rup_clauses"`
	DRATBytes               int     `json:"drat_bytes"`
	ProofMode               string  `json:"proof_mode"`
	LiteratureStatus        string  `json:"literature_status"`
	LiteratureRef           string  `json:"literature_ref"`
	CNFPath                 string  `json:"cnf_path"`
	DRATPath                string  `json:"drat_path,omitempty"`
	ModelPath               string  `json:"model_path,omitempty"`
	CertPath                string  `json:"cert_path"`
	CertDigest              string  `json:"cert_digest"`
	VerifiedByNoetherVerify bool    `json:"verified_by_noether_verify"`
}

func buildDiscoverySpecs(track string) ([]discoverySpec, error) {
	trackA := []discoverySpec{
		{ID: "wr3_1_1_1", Track: "track_a", Family: "WR_3(ax+by=cz)", Params: "a=1,b=1,c=1,d=0,distinct=true", Kind: "rado", Colors: 3, A: 1, B: 1, C: 1, D: 0, Distinct: true, ExpectedM: 24, LitStatus: "literature-validated", LitRef: "WS(3)=23 (Beeler & O'Neil 1979)", AllowWlogSym: true},
		{ID: "wr3_1_1_2", Track: "track_a", Family: "WR_3(ax+by=cz)", Params: "a=1,b=1,c=2,d=0,distinct=true", Kind: "rado", Colors: 3, A: 1, B: 1, C: 2, D: 0, Distinct: true, ExpectedM: 27, LitStatus: "newly-certified-grid-entry", LitRef: "Noether v3.0 WR_3 homogeneous grid", AllowWlogSym: true},
		{ID: "wr3_1_1_3", Track: "track_a", Family: "WR_3(ax+by=cz)", Params: "a=1,b=1,c=3,d=0,distinct=true", Kind: "rado", Colors: 3, A: 1, B: 1, C: 3, D: 0, Distinct: true, ExpectedM: 99, LitStatus: "newly-certified-grid-entry", LitRef: "Noether v3.0 WR_3 homogeneous grid", AllowWlogSym: true},
		{ID: "wr3_1_2_1", Track: "track_a", Family: "WR_3(ax+by=cz)", Params: "a=1,b=2,c=1,d=0,distinct=true", Kind: "rado", Colors: 3, A: 1, B: 2, C: 1, D: 0, Distinct: true, ExpectedM: 58, LitStatus: "newly-certified-grid-entry", LitRef: "Noether v3.0 WR_3 homogeneous grid", AllowWlogSym: true},
		{ID: "wr3_1_2_2", Track: "track_a", Family: "WR_3(ax+by=cz)", Params: "a=1,b=2,c=2,d=0,distinct=true", Kind: "rado", Colors: 3, A: 1, B: 2, C: 2, D: 0, Distinct: true, ExpectedM: 24, LitStatus: "newly-certified-grid-entry", LitRef: "Noether v3.0 WR_3 homogeneous grid", AllowWlogSym: true},
		{ID: "wr3_1_2_3", Track: "track_a", Family: "WR_3(ax+by=cz)", Params: "a=1,b=2,c=3,d=0,distinct=true", Kind: "rado", Colors: 3, A: 1, B: 2, C: 3, D: 0, Distinct: true, ExpectedM: 29, LitStatus: "newly-certified-grid-entry", LitRef: "Noether v3.0 WR_3 homogeneous grid", AllowWlogSym: true},
		{ID: "wr3_1_3_1", Track: "track_a", Family: "WR_3(ax+by=cz)", Params: "a=1,b=3,c=1,d=0,distinct=true", Kind: "rado", Colors: 3, A: 1, B: 3, C: 1, D: 0, Distinct: true, ExpectedM: 118, LitStatus: "newly-certified-grid-entry", LitRef: "Noether v3.0 WR_3 homogeneous grid", AllowWlogSym: true},
		{ID: "wr3_1_3_2", Track: "track_a", Family: "WR_3(ax+by=cz)", Params: "a=1,b=3,c=2,d=0,distinct=true", Kind: "rado", Colors: 3, A: 1, B: 3, C: 2, D: 0, Distinct: true, ExpectedM: 81, LitStatus: "newly-certified-grid-entry", LitRef: "Noether v3.0 WR_3 homogeneous grid", AllowWlogSym: true},
		{ID: "wr3_1_3_3", Track: "track_a", Family: "WR_3(ax+by=cz)", Params: "a=1,b=3,c=3,d=0,distinct=true", Kind: "rado", Colors: 3, A: 1, B: 3, C: 3, D: 0, Distinct: true, ExpectedM: 30, LitStatus: "newly-certified-grid-entry", LitRef: "Noether v3.0 WR_3 homogeneous grid", AllowWlogSym: true},
		{ID: "wr3_1_3_4", Track: "track_a", Family: "WR_3(ax+by=cz)", Params: "a=1,b=3,c=4,d=0,distinct=true", Kind: "rado", Colors: 3, A: 1, B: 3, C: 4, D: 0, Distinct: true, ExpectedM: 54, LitStatus: "newly-certified-grid-entry", LitRef: "Noether v3.0 WR_3 homogeneous grid", AllowWlogSym: true},
		{ID: "wr3_2_2_3", Track: "track_a", Family: "WR_3(ax+by=cz)", Params: "a=2,b=2,c=3,d=0,distinct=true", Kind: "rado", Colors: 3, A: 2, B: 2, C: 3, D: 0, Distinct: true, ExpectedM: 90, LitStatus: "newly-certified-grid-entry", LitRef: "Noether v3.0 WR_3 homogeneous grid", AllowWlogSym: true},
		{ID: "wr3_2_3_2", Track: "track_a", Family: "WR_3(ax+by=cz)", Params: "a=2,b=3,c=2,d=0,distinct=true", Kind: "rado", Colors: 3, A: 2, B: 3, C: 2, D: 0, Distinct: true, ExpectedM: 73, LitStatus: "newly-certified-grid-entry", LitRef: "Noether v3.0 WR_3 homogeneous grid", AllowWlogSym: true},
		{ID: "wr3_2_3_3", Track: "track_a", Family: "WR_3(ax+by=cz)", Params: "a=2,b=3,c=3,d=0,distinct=true", Kind: "rado", Colors: 3, A: 2, B: 3, C: 3, D: 0, Distinct: true, ExpectedM: 40, LitStatus: "newly-certified-grid-entry", LitRef: "Noether v3.0 WR_3 homogeneous grid", AllowWlogSym: true},
		{ID: "wr3_1_4_5", Track: "track_a", Family: "WR_3(ax+by=cz)", Params: "a=1,b=4,c=5,d=0,distinct=true", Kind: "rado", Colors: 3, A: 1, B: 4, C: 5, D: 0, Distinct: true, ExpectedM: 55, LitStatus: "newly-certified-grid-entry", LitRef: "Noether v3.0 WR_3 a+b=c boundary", AllowWlogSym: true},
		{ID: "wr3_2_3_5", Track: "track_a", Family: "WR_3(ax+by=cz)", Params: "a=2,b=3,c=5,d=0,distinct=true", Kind: "rado", Colors: 3, A: 2, B: 3, C: 5, D: 0, Distinct: true, ExpectedM: 48, LitStatus: "newly-certified-grid-entry", LitRef: "Noether v3.0 WR_3 a+b=c boundary", AllowWlogSym: true},
	}

	trackBShiftVals := []struct {
		d int
		m int
	}{
		{-4, 22}, {-3, 21}, {-2, 24}, {-1, 25}, {0, 24},
		{1, 35}, {2, 48}, {3, 61}, {4, 74}, {5, 87},
		{6, 100}, {7, 113}, {8, 126}, {9, 139}, {10, 152},
	}
	var trackB []discoverySpec
	for _, sv := range trackBShiftVals {
		id := fmt.Sprintf("wr3_shift_%d", sv.d)
		if sv.d < 0 {
			id = fmt.Sprintf("wr3_shift_m%d", -sv.d)
		}
		litStatus := "newly-certified-grid-entry"
		litRef := "Noether v3.0 WR_3(x+y+c=z); empirical 13c+22 for c=1..10 (cf. Schaal 1995)"
		if sv.d == 0 {
			litStatus = "literature-validated"
			litRef = "WS(3)=23 (Beeler & O'Neil 1979)"
		}
		trackB = append(trackB, discoverySpec{
			ID:           id,
			Track:        "track_b",
			Family:       "WR_3(x+y+c=z)",
			Params:       fmt.Sprintf("a=1,b=1,c=1,d=%d,distinct=true", sv.d),
			Kind:         "rado",
			Colors:       3,
			A:            1,
			B:            1,
			C:            1,
			D:            sv.d,
			Distinct:     true,
			ExpectedM:    sv.m,
			LitStatus:    litStatus,
			LitRef:       litRef,
			AllowWlogSym: true,
		})
	}

	trackC := []discoverySpec{
		{ID: "r3_x_1y_z", Track: "track_c", Family: "R_3(x+ky=z)", Params: "a=1,b=1,c=1,d=0,distinct=false", Kind: "rado", Colors: 3, A: 1, B: 1, C: 1, D: 0, Distinct: false, ExpectedM: 14, LitStatus: "literature-validated", LitRef: "Schur S(3)=13", AllowWlogSym: true},
		{ID: "r3_x_2y_z", Track: "track_c", Family: "R_3(x+ky=z)", Params: "a=1,b=2,c=1,d=0,distinct=false", Kind: "rado", Colors: 3, A: 1, B: 2, C: 1, D: 0, Distinct: false, ExpectedM: 43, LitStatus: "literature-validated", LitRef: "Beeler & O'Neil / literature anchor", AllowWlogSym: true},
		{ID: "r3_x_3y_z", Track: "track_c", Family: "R_3(x+ky=z)", Params: "a=1,b=3,c=1,d=0,distinct=false", Kind: "rado", Colors: 3, A: 1, B: 3, C: 1, D: 0, Distinct: false, ExpectedM: 94, LitStatus: "literature-validated", LitRef: "Literature anchor R_3(x+3y=z)=94", AllowWlogSym: true},
		{ID: "r3_x_4y_z", Track: "track_c", Family: "R_3(x+ky=z)", Params: "a=1,b=4,c=1,d=0,distinct=false", Kind: "rado", Colors: 3, A: 1, B: 4, C: 1, D: 0, Distinct: false, ExpectedM: 173, LitStatus: "literature-validated", LitRef: "Literature anchor R_3(x+4y=z)=173", AllowWlogSym: true},
		{ID: "r3_x_y_3z", Track: "track_c", Family: "R_3(x+y=3z)", Params: "a=1,b=1,c=3,d=0,distinct=false", Kind: "rado", Colors: 3, A: 1, B: 1, C: 3, D: 0, Distinct: false, ExpectedM: 54, LitStatus: "literature-validated", LitRef: "Literature anchor R_3(x+y=3z)=54", AllowWlogSym: true},
		{ID: "vdw_2_3_6", Track: "track_c", Family: "W(2;3,6)", Params: "ks=[3,6]", Kind: "vdw_asym", Ks: []int{3, 6}, ExpectedM: 32, LitStatus: "literature-validated", LitRef: "Landman & Robertson W(2;3,6)=32", AllowWlogSym: false},
		{ID: "vdw_2_4_4", Track: "track_c", Family: "W(2;4,4)", Params: "ks=[4,4]", Kind: "vdw_asym", Ks: []int{4, 4}, ExpectedM: 35, LitStatus: "literature-validated", LitRef: "Chvatal W(2;4,4)=35", AllowWlogSym: false},
		{ID: "wr2_shift_0", Track: "track_c", Family: "WR_2(x+y+c=z)", Params: "a=1,b=1,c=1,d=0,distinct=true", Kind: "rado", Colors: 2, A: 1, B: 1, C: 1, D: 0, Distinct: true, ExpectedM: 9, LitStatus: "literature-validated", LitRef: "WS(2)=8", AllowWlogSym: true},
		{ID: "wr2_shift_1", Track: "track_c", Family: "WR_2(x+y+c=z)", Params: "a=1,b=1,c=1,d=1,distinct=true", Kind: "rado", Colors: 2, A: 1, B: 1, C: 1, D: 1, Distinct: true, ExpectedM: 12, LitStatus: "literature-validated", LitRef: "WR_2 shift check", AllowWlogSym: true},
		{ID: "wr2_shift_2", Track: "track_c", Family: "WR_2(x+y+c=z)", Params: "a=1,b=1,c=1,d=2,distinct=true", Kind: "rado", Colors: 2, A: 1, B: 1, C: 1, D: 2, Distinct: true, ExpectedM: 16, LitStatus: "literature-validated", LitRef: "WR_2 shift check", AllowWlogSym: true},
		{ID: "wr2_shift_3", Track: "track_c", Family: "WR_2(x+y+c=z)", Params: "a=1,b=1,c=1,d=3,distinct=true", Kind: "rado", Colors: 2, A: 1, B: 1, C: 1, D: 3, Distinct: true, ExpectedM: 20, LitStatus: "literature-validated", LitRef: "WR_2 shift check", AllowWlogSym: true},
		{ID: "wr2_shift_4", Track: "track_c", Family: "WR_2(x+y+c=z)", Params: "a=1,b=1,c=1,d=4,distinct=true", Kind: "rado", Colors: 2, A: 1, B: 1, C: 1, D: 4, Distinct: true, ExpectedM: 24, LitStatus: "literature-validated", LitRef: "WR_2 shift check", AllowWlogSym: true},
	}

	switch track {
	case "a":
		return trackA, nil
	case "b":
		return trackB, nil
	case "c":
		return trackC, nil
	case "all":
		out := make([]discoverySpec, 0, len(trackA)+len(trackB)+len(trackC))
		out = append(out, trackA...)
		out = append(out, trackB...)
		out = append(out, trackC...)
		return out, nil
	default:
		return nil, fmt.Errorf("invalid --track %q (expected a, b, c, or all)", track)
	}
}

func cmdDiscover(args []string) int {
	fs := flag.NewFlagSet("discover", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	track := fs.String("track", "c", "campaign track: a, b, c, or all")
	outDir := fs.String("out-dir", "discoveries", "output directory for proofs and results.json")
	mode := fs.String("mode", "v3", "solver mode: v3 or cnc")
	workers := fs.Int("workers", runtime.GOMAXPROCS(0), "parallel worker count for cnc")
	depth := fs.Int("depth", 3, "cube tree depth for cnc")
	wlogFirstZero := fs.Bool("wlog-first-zero", false, "include WLOG color(1)=0 symmetry-breaking unit clause (recorded honestly as sym_broken_wlog)")
	raw := fs.Bool("raw", false, "force zero-trust-gap raw proofs (disables --wlog-first-zero)")
	limit := fs.Int("limit", 0, "optional cap on number of specs to run (0 = all in track)")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if fs.NArg() != 0 {
		fmt.Fprintln(os.Stderr, "usage: noether discover --track=<a|b|c|all> --out-dir=<dir> [--mode=v3|cnc] [--workers=N] [--wlog-first-zero] [--raw]")
		return 2
	}
	if *mode != "v3" && *mode != "cnc" {
		fmt.Fprintf(os.Stderr, "error: invalid --mode %q (expected v3 or cnc)\n", *mode)
		return 2
	}
	if *workers <= 0 {
		*workers = 1
	}

	specs, err := buildDiscoverySpecs(*track)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}
	if *limit > 0 && *limit < len(specs) {
		specs = specs[:*limit]
	}

	verifyBin := findNoetherVerifyBin()
	useWlog := *wlogFirstZero && !*raw

	entries := make([]discoveryEntry, 0, len(specs)*2)
	failed := false

	for _, sp := range specs {
		pair := []struct {
			n       int
			verdict string
		}{
			{sp.ExpectedM - 1, "SAT"},
			{sp.ExpectedM, "UNSAT"},
		}
		for _, item := range pair {
			wlog := useWlog && sp.AllowWlogSym && item.verdict == "UNSAT"
			proofMode := "raw"
			if wlog {
				proofMode = "sym_broken_wlog"
			}

			var cnf sat.CNF
			var encErr error
			if sp.Kind == "rado" {
				cnf, encErr = sat.GeneralizedRadoCNF(item.n, sp.Colors, sp.A, sp.B, sp.C, sp.D, sp.Distinct, wlog)
			} else {
				cnf = sat.VanDerWaerdenAsymCNF(item.n, sp.Ks)
			}
			if encErr != nil {
				fmt.Fprintf(os.Stderr, "FAIL %s n=%d encode: %v\n", sp.ID, item.n, encErr)
				failed = true
				continue
			}

			proofDir := filepath.Join(*outDir, "proofs", sp.Track)
			stem := fmt.Sprintf("%s_n%d", sp.ID, item.n)
			cnfPath := filepath.Join(proofDir, stem+".cnf")
			certPath := filepath.Join(proofDir, stem+".cert.json")
			dratPath := ""
			modelPath := ""

			var cnfBuf strings.Builder
			fmt.Fprintf(&cnfBuf, "c id=%s family=%s %s n=%d expected=%s\n", sp.ID, sp.Family, sp.Params, item.n, item.verdict)
			if wlog {
				cnfBuf.WriteString("c proof_mode=sym_broken_wlog (WLOG color(1)=0 by color-permutation symmetry)\n")
			} else {
				cnfBuf.WriteString("c proof_mode=raw\n")
			}
			cnfBuf.WriteString(sat.FormatDIMACS(cnf))
			cnfText := cnfBuf.String()
			cnfSum := sha256.Sum256([]byte(cnfText))
			cnfSHA := hex.EncodeToString(cnfSum[:])

			if err := writeFileAtomicDirs(cnfPath, []byte(cnfText)); err != nil {
				fmt.Fprintf(os.Stderr, "FAIL %s n=%d write cnf: %v\n", sp.ID, item.n, err)
				failed = true
				continue
			}

			needProof := item.verdict == "UNSAT"
			sopts := sat.SolveOptions{
				Mode:      "v3",
				EmitProof: needProof,
				EmitDRAT:  needProof,
			}

			solveStart := time.Now()
			var res sat.Result
			if *mode == "cnc" {
				res = sat.SolveParallelCnC(cnf, sat.CnCOptions{
					Depth:     *depth,
					Workers:   *workers,
					ProofMode: sat.ProofModeRaw,
					Solve:     sopts,
				})
			} else {
				res = sat.SolveWithOptions(cnf, nil, sopts)
			}
			solveMS := durMS(time.Since(solveStart))

			if res.Status != item.verdict {
				fmt.Fprintf(os.Stderr, "FAIL %s n=%d: expected %s, got %s\n", sp.ID, item.n, item.verdict, res.Status)
				failed = true
				continue
			}

			var (
				ob          kernel.Obligation
				obErr       error
				dratBytes   int
				rupClauses  int
				verifyStart = time.Now()
			)

			rawClauses := make([][]int32, len(cnf.Clauses))
			for i, cl := range cnf.Clauses {
				rawClauses[i] = []int32(cl)
			}

			if res.Status == "SAT" {
				modelPath = filepath.Join(proofDir, stem+".model.json")
				if err := writeStrictModelJSON(modelPath, res.Model); err != nil {
					fmt.Fprintf(os.Stderr, "FAIL %s n=%d write model: %v\n", sp.ID, item.n, err)
					failed = true
					continue
				}
				if err := drat.VerifyModel(cnf.NumVars, rawClauses, res.Model); err != nil {
					fmt.Fprintf(os.Stderr, "FAIL %s n=%d verify model: %v\n", sp.ID, item.n, err)
					failed = true
					continue
				}
				ob, obErr = kernel.NewObligation(
					stem,
					diag.Span{File: cnfPath, Line: 1, Col: 1},
					kernel.StatusProved,
					kernel.RuleSatModel,
					fmt.Sprintf("SAT %s n=%d", sp.ID, item.n),
					kernel.SatModelEvidence{
						NumVars: cnf.NumVars,
						Clauses: cnf.Clauses,
						Model:   res.Model,
					},
				)
			} else {
				dratPath = filepath.Join(proofDir, stem+".drat")
				dratText := drat.FormatDRAT(res.DRATTrace)
				dratBytes = len(dratText)
				if err := writeFileAtomicDirs(dratPath, []byte(dratText)); err != nil {
					fmt.Fprintf(os.Stderr, "FAIL %s n=%d write drat: %v\n", sp.ID, item.n, err)
					failed = true
					continue
				}
				if _, err := drat.Verify(cnf.NumVars, rawClauses, res.DRATTrace, drat.Options{}); err != nil {
					fmt.Fprintf(os.Stderr, "FAIL %s n=%d verify drat: %v\n", sp.ID, item.n, err)
					failed = true
					continue
				}
				rupTrace := res.RUPTrace
				if len(rupTrace) == 0 {
					for _, st := range res.DRATTrace {
						if !st.Delete {
							rupTrace = append(rupTrace, rup.Clause(st.Clause))
						}
					}
				}
				rupClauses = len(rupTrace)
				ob, obErr = kernel.NewObligation(
					stem,
					diag.Span{File: cnfPath, Line: 1, Col: 1},
					kernel.StatusRefuted,
					kernel.RuleSatUnsatRup,
					fmt.Sprintf("UNSAT %s n=%d", sp.ID, item.n),
					kernel.SatUnsatRupEvidence{
						NumVars: cnf.NumVars,
						Clauses: cnf.Clauses,
						Trace:   rupTrace,
					},
				)
			}
			if obErr != nil {
				fmt.Fprintf(os.Stderr, "FAIL %s n=%d obligation: %v\n", sp.ID, item.n, obErr)
				failed = true
				continue
			}

			cert := kernel.FinalizeCert(cnfSHA, []kernel.Obligation{ob})
			if err := kernel.Verify(cert); err != nil {
				fmt.Fprintf(os.Stderr, "FAIL %s n=%d kernel verify: %v\n", sp.ID, item.n, err)
				failed = true
				continue
			}
			if err := kernel.WriteJSON(certPath, cert); err != nil {
				fmt.Fprintf(os.Stderr, "FAIL %s n=%d write cert: %v\n", sp.ID, item.n, err)
				failed = true
				continue
			}

			verifiedByBin := false
			if verifyBin != "" {
				vArgs := []string{"--cert", certPath}
				okCert := exec.Command(verifyBin, vArgs...).Run() == nil
				var okProof bool
				if res.Status == "SAT" {
					okProof = exec.Command(verifyBin, "--dimacs", cnfPath, "--model", modelPath).Run() == nil
				} else {
					okProof = exec.Command(verifyBin, "--dimacs", cnfPath, "--drat", dratPath).Run() == nil
				}
				verifiedByBin = okCert && okProof
				if !verifiedByBin {
					fmt.Fprintf(os.Stderr, "FAIL %s n=%d noether-verify rejected artifact\n", sp.ID, item.n)
					failed = true
				}
			}
			verifyMS := durMS(time.Since(verifyStart))

			entry := discoveryEntry{
				ID:                      stem,
				Family:                  sp.Family,
				Params:                  sp.Params,
				N:                       item.n,
				Verdict:                 item.verdict,
				Status:                  string(cert.OverallStatus),
				SolveMS:                 solveMS,
				VerifyMS:                verifyMS,
				RUPClauses:              rupClauses,
				DRATBytes:               dratBytes,
				ProofMode:               proofMode,
				LiteratureStatus:        sp.LitStatus,
				LiteratureRef:           sp.LitRef,
				CNFPath:                 cnfPath,
				DRATPath:                dratPath,
				ModelPath:               modelPath,
				CertPath:                certPath,
				CertDigest:              cert.KernelDigestSHA256,
				VerifiedByNoetherVerify: verifiedByBin,
			}
			entries = append(entries, entry)
			fmt.Printf("OK %-22s n=%-3d %-5s mode=%-15s solve_ms=%7.2f verify_ms=%6.2f rup=%-6d drat_bytes=%-8d nv=%t\n",
				sp.ID, item.n, item.verdict, proofMode, solveMS, verifyMS, rupClauses, dratBytes, verifiedByBin)
		}
	}

	resultsPath := filepath.Join(*outDir, "results.json")
	data, err := json.MarshalIndent(entries, "", "  ")
	if err != nil {
		fmt.Fprintf(os.Stderr, "error marshaling results.json: %v\n", err)
		return 1
	}
	data = append(data, '\n')
	if err := writeFileAtomicDirs(resultsPath, data); err != nil {
		fmt.Fprintf(os.Stderr, "error writing %q: %v\n", resultsPath, err)
		return 1
	}
	fmt.Printf("wrote %d discovery entries -> %s\n", len(entries), resultsPath)
	if failed {
		return 1
	}
	return 0
}

func findNoetherVerifyBin() string {
	candidates := []string{
		filepath.Join("bin", "noether-verify"),
	}
	if exe, err := os.Executable(); err == nil {
		candidates = append([]string{filepath.Join(filepath.Dir(exe), "noether-verify")}, candidates...)
	}
	for _, c := range candidates {
		if info, err := os.Stat(c); err == nil && !info.IsDir() && info.Mode()&0o111 != 0 {
			return c
		}
	}
	return ""
}
