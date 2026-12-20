package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"
	"runtime"
	"strings"
	"time"

	"noether/internal/drat"
	"noether/internal/kernel"
)

const (
	exitValid   = 0
	exitInvalid = 1
	exitUsage   = 2

	maxModelJSONDepth = 32
)

var tcbPackages = []string{
	"noether/cmd/noether-verify",
	"noether/internal/diag",
	"noether/internal/drat",
	"noether/internal/kernel",
	"noether/internal/num",
	"noether/internal/sat/rup",
}

type verifyReport struct {
	Mode             string  `json:"mode"`
	Valid            bool    `json:"valid"`
	Status           string  `json:"status,omitempty"`
	Path             string  `json:"path,omitempty"`
	DIMACS           string  `json:"dimacs,omitempty"`
	DRAT             string  `json:"drat,omitempty"`
	Model            string  `json:"model,omitempty"`
	Schema           string  `json:"schema,omitempty"`
	Digest           string  `json:"digest,omitempty"`
	Obligations      int     `json:"obligations,omitempty"`
	NumVars          int     `json:"num_vars,omitempty"`
	NumClauses       int     `json:"num_clauses,omitempty"`
	Steps            int     `json:"steps,omitempty"`
	RUPSteps         int     `json:"rup_steps,omitempty"`
	RATSteps         int     `json:"rat_steps,omitempty"`
	DelSteps         int     `json:"del_steps,omitempty"`
	PropSteps        int64   `json:"prop_steps,omitempty"`
	AllowDanglingDel bool    `json:"allow_dangling_delete,omitempty"`
	ElapsedMs        float64 `json:"elapsed_ms"`
	Error            string  `json:"error,omitempty"`
}

type tcbInfoReport struct {
	Mode         string   `json:"mode"`
	Executable   string   `json:"executable"`
	SHA256       string   `json:"sha256"`
	GoVersion    string   `json:"go_version"`
	GOOS         string   `json:"goos"`
	GOARCH       string   `json:"goarch"`
	ExternalDeps int      `json:"external_deps"`
	ZeroExtDeps  bool     `json:"zero_external_deps"`
	Packages     []string `json:"packages"`
}

func main() {
	os.Exit(run(os.Args[1:], os.Stdout, os.Stderr))
}

func run(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("noether-verify", flag.ContinueOnError)
	fs.SetOutput(stderr)

	var (
		certPath            = fs.String("cert", "", "verify a cert/v1 or cert/v2 JSON certificate")
		dimacsPath          = fs.String("dimacs", "", "path to DIMACS CNF file")
		dratPath            = fs.String("drat", "", "path to ASCII DRAT proof file (requires --dimacs)")
		modelPath           = fs.String("model", "", "path to SAT model JSON file (requires --dimacs)")
		allowDanglingDelete = fs.Bool("allow-dangling-delete", false, "allow deleting clauses not present in the active DB during DRAT verification")
		batchPath           = fs.String("batch", "", "verify a directory of artifacts or a newline-delimited manifest file")
		tcbInfo             = fs.Bool("tcb-info", false, "print TCB package allowlist, binary SHA-256, and Go build info")
		jsonOut             = fs.Bool("json", false, "emit machine-readable JSON output")
	)

	fs.Usage = func() {
		fmt.Fprintf(stderr, "Usage:\n")
		fmt.Fprintf(stderr, "  noether-verify --cert <file.json> [--json]\n")
		fmt.Fprintf(stderr, "  noether-verify --dimacs <file.cnf> --drat <file.drat> [--allow-dangling-delete] [--json]\n")
		fmt.Fprintf(stderr, "  noether-verify --dimacs <file.cnf> --model <model.json> [--json]\n")
		fmt.Fprintf(stderr, "  noether-verify --batch <dir-or-list> [--allow-dangling-delete] [--json]\n")
		fmt.Fprintf(stderr, "  noether-verify --tcb-info [--json]\n")
	}

	if err := fs.Parse(args); err != nil {
		return exitUsage
	}
	if fs.NArg() != 0 {
		fmt.Fprintf(stderr, "error: unexpected positional arguments: %s\n", strings.Join(fs.Args(), " "))
		fs.Usage()
		return exitUsage
	}

	hasCert := *certPath != ""
	hasBatch := *batchPath != ""
	hasDIMACSGroup := *dimacsPath != "" || *dratPath != "" || *modelPath != ""

	modeCount := 0
	if *tcbInfo {
		modeCount++
	}
	if hasCert {
		modeCount++
	}
	if hasBatch {
		modeCount++
	}
	if hasDIMACSGroup {
		modeCount++
	}

	if modeCount == 0 {
		fmt.Fprintf(stderr, "error: no verification mode specified\n")
		fs.Usage()
		return exitUsage
	}
	if modeCount > 1 {
		fmt.Fprintf(stderr, "error: specify exactly one mode (--cert, --dimacs --drat/--model, --batch, or --tcb-info)\n")
		fs.Usage()
		return exitUsage
	}

	if *allowDanglingDelete && !hasBatch && *dratPath == "" {
		fmt.Fprintf(stderr, "error: --allow-dangling-delete is only valid with --drat or --batch\n")
		return exitUsage
	}

	switch {
	case *tcbInfo:
		rep, err := buildTCBInfo()
		if err != nil {
			if *jsonOut {
				_ = writeJSON(stdout, map[string]any{"mode": "tcb-info", "valid": false, "error": err.Error()})
			} else {
				fmt.Fprintf(stderr, "error: %v\n", err)
			}
			return exitInvalid
		}
		if *jsonOut {
			_ = writeJSON(stdout, rep)
		} else {
			printTCBInfo(stdout, rep)
		}
		return exitValid

	case hasCert:
		rep := verifyCertFile(*certPath)
		if *jsonOut {
			_ = writeJSON(stdout, rep)
		} else {
			printVerifyReport(stdout, rep)
		}
		if rep.Valid {
			return exitValid
		}
		return exitInvalid

	case hasDIMACSGroup:
		if *dimacsPath == "" {
			fmt.Fprintf(stderr, "error: --dimacs is required with --drat or --model\n")
			return exitUsage
		}
		if *dratPath != "" && *modelPath != "" {
			fmt.Fprintf(stderr, "error: specify only one of --drat or --model\n")
			return exitUsage
		}
		if *dratPath == "" && *modelPath == "" {
			fmt.Fprintf(stderr, "error: --dimacs requires either --drat or --model\n")
			return exitUsage
		}
		var rep verifyReport
		if *dratPath != "" {
			rep = verifyDIMACSDRAT(*dimacsPath, *dratPath, *allowDanglingDelete)
		} else {
			rep = verifyDIMACSModel(*dimacsPath, *modelPath)
		}
		if *jsonOut {
			_ = writeJSON(stdout, rep)
		} else {
			printVerifyReport(stdout, rep)
		}
		if rep.Valid {
			return exitValid
		}
		return exitInvalid

	case hasBatch:
		rep := runBatch(*batchPath, *allowDanglingDelete)
		if *jsonOut {
			_ = writeJSON(stdout, rep)
		} else {
			printBatchReport(stdout, rep)
		}
		if rep.Valid {
			return exitValid
		}
		return exitInvalid
	}

	return exitUsage
}

func verifyCertFile(path string) verifyReport {
	start := time.Now()
	rep := verifyReport{
		Mode: "cert",
		Path: path,
	}
	c, err := kernel.ReadJSON(path)
	if err != nil {
		rep.Error = err.Error()
		rep.ElapsedMs = elapsedMs(start)
		return rep
	}
	rep.Schema = c.Schema
	rep.Status = string(c.OverallStatus)
	rep.Digest = c.KernelDigestSHA256
	rep.Obligations = len(c.Obligations)
	if err := kernel.Verify(c); err != nil {
		rep.Error = err.Error()
		rep.ElapsedMs = elapsedMs(start)
		return rep
	}
	rep.Valid = true
	rep.ElapsedMs = elapsedMs(start)
	return rep
}

func verifyDIMACSDRAT(dimacsPath, dratPath string, allowDanglingDelete bool) verifyReport {
	start := time.Now()
	opts := drat.Options{AllowDanglingDelete: allowDanglingDelete}
	rep := verifyReport{
		Mode:             "drat",
		DIMACS:           dimacsPath,
		DRAT:             dratPath,
		AllowDanglingDel: allowDanglingDelete,
	}
	numVars, clauses, err := readDIMACSFile(dimacsPath, opts)
	if err != nil {
		rep.Error = err.Error()
		rep.ElapsedMs = elapsedMs(start)
		return rep
	}
	rep.NumVars = numVars
	rep.NumClauses = len(clauses)

	df, err := os.Open(dratPath)
	if err != nil {
		rep.Error = fmt.Sprintf("open drat %q: %v", dratPath, err)
		rep.ElapsedMs = elapsedMs(start)
		return rep
	}
	defer df.Close()

	steps, err := drat.ParseDRAT(df, numVars, opts)
	if err != nil {
		rep.Error = fmt.Sprintf("parse drat %q: %v", dratPath, err)
		rep.ElapsedMs = elapsedMs(start)
		return rep
	}
	rep.Steps = len(steps)

	res, err := drat.Verify(numVars, clauses, steps, opts)
	rep.RUPSteps = res.RUPSteps
	rep.RATSteps = res.RATSteps
	rep.DelSteps = res.DelSteps
	rep.PropSteps = res.PropSteps
	if err != nil {
		rep.Error = err.Error()
		rep.ElapsedMs = elapsedMs(start)
		return rep
	}
	if !res.Valid {
		rep.Error = "DRAT verification returned invalid result"
		rep.ElapsedMs = elapsedMs(start)
		return rep
	}
	rep.Valid = true
	rep.Status = "UNSAT"
	rep.ElapsedMs = elapsedMs(start)
	return rep
}

func verifyDIMACSModel(dimacsPath, modelPath string) verifyReport {
	start := time.Now()
	rep := verifyReport{
		Mode:   "model",
		DIMACS: dimacsPath,
		Model:  modelPath,
	}
	numVars, clauses, err := readDIMACSFile(dimacsPath, drat.Options{})
	if err != nil {
		rep.Error = err.Error()
		rep.ElapsedMs = elapsedMs(start)
		return rep
	}
	rep.NumVars = numVars
	rep.NumClauses = len(clauses)

	data, err := os.ReadFile(modelPath)
	if err != nil {
		rep.Error = fmt.Sprintf("read model %q: %v", modelPath, err)
		rep.ElapsedMs = elapsedMs(start)
		return rep
	}
	model, err := parseModelJSON(data, numVars)
	if err != nil {
		rep.Error = fmt.Sprintf("parse model %q: %v", modelPath, err)
		rep.ElapsedMs = elapsedMs(start)
		return rep
	}
	if err := drat.VerifyModel(numVars, clauses, model); err != nil {
		rep.Error = err.Error()
		rep.ElapsedMs = elapsedMs(start)
		return rep
	}
	rep.Valid = true
	rep.Status = "SAT"
	rep.ElapsedMs = elapsedMs(start)
	return rep
}

func readDIMACSFile(path string, opts drat.Options) (int, [][]int32, error) {
	f, err := os.Open(path)
	if err != nil {
		return 0, nil, fmt.Errorf("open dimacs %q: %w", path, err)
	}
	defer f.Close()
	numVars, clauses, err := drat.ParseDIMACS(f, opts)
	if err != nil {
		return 0, nil, fmt.Errorf("parse dimacs %q: %w", path, err)
	}
	return numVars, clauses, nil
}

// parseModelJSON strictly parses a SAT assignment from JSON as one of:
//   - []bool (0-indexed assignment of length numVars)
//   - []int  (1-indexed signed DIMACS literals covering 1..numVars with no duplicates)
//   - {"model": []bool} or {"model": []int}
func parseModelJSON(data []byte, numVars int) ([]bool, error) {
	trimmed := bytes.TrimSpace(data)
	if len(trimmed) == 0 {
		return nil, fmt.Errorf("empty model JSON")
	}
	if err := checkStrictModelJSON(trimmed); err != nil {
		return nil, err
	}

	var arrRaw json.RawMessage
	switch trimmed[0] {
	case '[':
		arrRaw = trimmed
	case '{':
		var wrapper struct {
			Model json.RawMessage `json:"model"`
		}
		dec := json.NewDecoder(bytes.NewReader(trimmed))
		dec.DisallowUnknownFields()
		if err := dec.Decode(&wrapper); err != nil {
			return nil, fmt.Errorf("invalid model wrapper object: %w", err)
		}
		if err := ensureEOF(dec); err != nil {
			return nil, err
		}
		arrRaw = bytes.TrimSpace(wrapper.Model)
		if len(arrRaw) == 0 || bytes.Equal(arrRaw, []byte("null")) {
			return nil, fmt.Errorf("model object missing non-null \"model\" field")
		}
	default:
		return nil, fmt.Errorf("expected JSON array or object with \"model\" field")
	}

	if len(arrRaw) == 0 || arrRaw[0] != '[' {
		return nil, fmt.Errorf("model value must be a JSON array")
	}

	var boolPtrs []*bool
	if err := decodeExact(arrRaw, &boolPtrs); err == nil {
		if len(boolPtrs) != numVars {
			return nil, fmt.Errorf("model length %d does not match numVars=%d", len(boolPtrs), numVars)
		}
		bools := make([]bool, numVars)
		for i, bp := range boolPtrs {
			if bp == nil {
				return nil, fmt.Errorf("model element at index %d is null", i)
			}
			bools[i] = *bp
		}
		return bools, nil
	}

	var lits []int64
	if err := decodeExact(arrRaw, &lits); err != nil {
		return nil, fmt.Errorf("model array must be []bool or []int: %w", err)
	}
	return signedLitsToModel(lits, numVars)
}

func signedLitsToModel(lits []int64, numVars int) ([]bool, error) {
	if numVars < 0 {
		return nil, fmt.Errorf("invalid numVars=%d", numVars)
	}
	model := make([]bool, numVars)
	seen := make([]bool, numVars)
	for i, lit := range lits {
		if lit == 0 {
			return nil, fmt.Errorf("invalid literal 0 at index %d (expected signed 1-indexed literal)", i)
		}
		if lit == -1<<63 {
			return nil, fmt.Errorf("literal overflow at index %d", i)
		}
		v := lit
		val := true
		if v < 0 {
			v = -v
			val = false
		}
		if v < 1 || v > int64(numVars) {
			return nil, fmt.Errorf("literal %d at index %d out of range [1, %d]", lit, i, numVars)
		}
		idx := int(v - 1)
		if seen[idx] {
			return nil, fmt.Errorf("duplicate variable %d in signed-literal model", v)
		}
		seen[idx] = true
		model[idx] = val
	}
	for i, ok := range seen {
		if !ok {
			return nil, fmt.Errorf("signed-literal model missing assignment for variable %d", i+1)
		}
	}
	return model, nil
}

func decodeExact(data []byte, dst any) error {
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.DisallowUnknownFields()
	if err := dec.Decode(dst); err != nil {
		return err
	}
	return ensureEOF(dec)
}

func ensureEOF(dec *json.Decoder) error {
	if tok, err := dec.Token(); err != io.EOF {
		if err != nil {
			return fmt.Errorf("trailing garbage after JSON value: %w", err)
		}
		return fmt.Errorf("trailing JSON token %v after value", tok)
	}
	return nil
}

func checkStrictModelJSON(data []byte) error {
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.UseNumber()
	if err := scanStrictValue(dec, 0); err != nil {
		return err
	}
	return ensureEOF(dec)
}

func scanStrictValue(dec *json.Decoder, depth int) error {
	if depth > maxModelJSONDepth {
		return fmt.Errorf("JSON nesting depth exceeds limit %d", maxModelJSONDepth)
	}
	tok, err := dec.Token()
	if err != nil {
		return err
	}
	delim, ok := tok.(json.Delim)
	if !ok {
		return nil
	}
	switch delim {
	case '{':
		seen := make(map[string]struct{})
		for dec.More() {
			ktok, err := dec.Token()
			if err != nil {
				return err
			}
			key, ok := ktok.(string)
			if !ok {
				return fmt.Errorf("expected object key string, got %T", ktok)
			}
			norm := strings.ToLower(key)
			if _, dup := seen[norm]; dup {
				return fmt.Errorf("duplicate JSON object key %q", key)
			}
			seen[norm] = struct{}{}
			if key != "model" {
				return fmt.Errorf("unknown JSON object key %q (expected \"model\")", key)
			}
			if err := scanStrictValue(dec, depth+1); err != nil {
				return err
			}
		}
		end, err := dec.Token()
		if err != nil {
			return err
		}
		if end != json.Delim('}') {
			return fmt.Errorf("expected '}', got %v", end)
		}
		return nil
	case '[':
		for dec.More() {
			if err := scanStrictValue(dec, depth+1); err != nil {
				return err
			}
		}
		end, err := dec.Token()
		if err != nil {
			return err
		}
		if end != json.Delim(']') {
			return fmt.Errorf("expected ']', got %v", end)
		}
		return nil
	default:
		return fmt.Errorf("unexpected JSON delimiter %q", delim)
	}
}

func buildTCBInfo() (tcbInfoReport, error) {
	exe, err := os.Executable()
	if err != nil {
		return tcbInfoReport{}, fmt.Errorf("resolve executable path: %w", err)
	}
	data, err := os.ReadFile(exe)
	if err != nil {
		return tcbInfoReport{}, fmt.Errorf("read executable %q: %w", exe, err)
	}
	sum := sha256.Sum256(data)
	pkgs := make([]string, len(tcbPackages))
	copy(pkgs, tcbPackages)
	return tcbInfoReport{
		Mode:         "tcb-info",
		Executable:   exe,
		SHA256:       hex.EncodeToString(sum[:]),
		GoVersion:    runtime.Version(),
		GOOS:         runtime.GOOS,
		GOARCH:       runtime.GOARCH,
		ExternalDeps: 0,
		ZeroExtDeps:  true,
		Packages:     pkgs,
	}, nil
}

func writeJSON(w io.Writer, v any) error {
	enc := json.NewEncoder(w)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	return enc.Encode(v)
}

func printVerifyReport(w io.Writer, rep verifyReport) {
	if rep.Valid {
		switch rep.Mode {
		case "cert":
			fmt.Fprintf(w, "VALID cert %s (schema=%s status=%s obligations=%d digest=%s %.2fms)\n",
				rep.Path, rep.Schema, rep.Status, rep.Obligations, rep.Digest, rep.ElapsedMs)
		case "drat":
			fmt.Fprintf(w, "VALID drat %s + %s (status=%s vars=%d clauses=%d rup=%d rat=%d del=%d %.2fms)\n",
				rep.DIMACS, rep.DRAT, rep.Status, rep.NumVars, rep.NumClauses, rep.RUPSteps, rep.RATSteps, rep.DelSteps, rep.ElapsedMs)
		case "model":
			fmt.Fprintf(w, "VALID model %s + %s (status=%s vars=%d clauses=%d %.2fms)\n",
				rep.DIMACS, rep.Model, rep.Status, rep.NumVars, rep.NumClauses, rep.ElapsedMs)
		}
		return
	}
	target := rep.Path
	if target == "" {
		target = strings.TrimSpace(rep.DIMACS + " " + rep.DRAT + rep.Model)
	}
	fmt.Fprintf(w, "INVALID %s %s: %s\n", rep.Mode, target, rep.Error)
}

func printTCBInfo(w io.Writer, rep tcbInfoReport) {
	fmt.Fprintf(w, "noether-verify TCB info\n")
	fmt.Fprintf(w, "  executable:    %s\n", rep.Executable)
	fmt.Fprintf(w, "  sha256:        %s\n", rep.SHA256)
	fmt.Fprintf(w, "  go_version:    %s (%s/%s)\n", rep.GoVersion, rep.GOOS, rep.GOARCH)
	fmt.Fprintf(w, "  external_deps: %d (zero_external_deps=%v)\n", rep.ExternalDeps, rep.ZeroExtDeps)
	fmt.Fprintf(w, "  tcb_packages:\n")
	for _, p := range rep.Packages {
		fmt.Fprintf(w, "    - %s\n", p)
	}
}

func elapsedMs(start time.Time) float64 {
	return float64(time.Since(start).Microseconds()) / 1000.0
}
