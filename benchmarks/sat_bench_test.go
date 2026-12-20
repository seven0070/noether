package benchmarks

import (
	"bytes"
	"context"
	"encoding/csv"
	"encoding/json"
	"fmt"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"testing"
	"time"

	"noether/internal/drat"
	"noether/internal/sat"
	"noether/internal/sat/rup"
)

const (
	defaultTimeoutSec   = 20
	dratVerifyLimitSec  = 30
	benchSchemaVersion  = "noether-bench/v3.0"
	defaultCnCDepth     = 3
)

type benchInstance struct {
	Name     string
	Family   string
	Expected string // "SAT" | "UNSAT"
	Build    func() (sat.CNF, error)
}

type solverConfig struct {
	Mode    string // "v2" | "v3-glucose" | "v3-luby" | "v3-cnc"
	Depth   int
	Workers int
	SATMode string // "v2" | "v3"
	Restart string // "glucose" | "luby"
	IsCnC   bool
}

type HostInfo struct {
	Uname      string `json:"uname"`
	OS         string `json:"os"`
	Arch       string `json:"arch"`
	CPUModel   string `json:"cpu_model"`
	NProc      int    `json:"nproc"`
	GOMAXPROCS int    `json:"gomaxprocs"`
	GoVersion  string `json:"go_version"`
	CGOEnabled string `json:"cgo_enabled"`
}

type BenchRow struct {
	Instance        string  `json:"instance"`
	Family          string  `json:"family"`
	Expected        string  `json:"expected"`
	NumVars         int     `json:"num_vars"`
	NumClauses      int     `json:"num_clauses"`
	SolverMode      string  `json:"solver_mode"`
	Depth           int     `json:"depth"`
	Workers         int     `json:"workers"`
	Status          string  `json:"status"`
	WallMS          float64 `json:"wall_ms"`
	Conflicts       int64   `json:"conflicts"`
	ConflictsPerSec float64 `json:"conflicts_per_sec"`
	Decisions       int64   `json:"decisions"`
	Propagates      int64   `json:"propagates"`
	Restarts        int64   `json:"restarts"`
	Learned         int64   `json:"learned"`
	Deleted         int64   `json:"deleted"`
	Glue            int64   `json:"glue"`
	PeakHeapBytes   uint64  `json:"peak_heap_bytes"`
	ProofClauses    int     `json:"proof_clauses"`
	DRATSteps       int     `json:"drat_steps"`
	DRATBytes       int64   `json:"drat_bytes"`
	RUPVerifyMS     float64 `json:"rup_verify_ms"`
	DRATVerifyMS    float64 `json:"drat_verify_ms"`
	Verified        bool    `json:"verified"`
	Error           string  `json:"error,omitempty"`
}

type ModeSummary struct {
	ModeKey             string  `json:"mode_key"`
	SolverMode          string  `json:"solver_mode"`
	Depth               int     `json:"depth"`
	Workers             int     `json:"workers"`
	TotalInstances      int     `json:"total_instances"`
	Solved              int     `json:"solved"`
	Verified            int     `json:"verified"`
	Timeouts            int     `json:"timeouts"`
	Errors              int     `json:"errors"`
	TotalWallMS         float64 `json:"total_wall_ms"`
	SharedWithV2Count   int     `json:"shared_with_v2_count"`
	SharedV2WallMS      float64 `json:"shared_v2_wall_ms"`
	SharedModeWallMS    float64 `json:"shared_mode_wall_ms"`
	SpeedupVsV2Shared   float64 `json:"speedup_vs_v2_shared"`
	GeoMeanSpeedupVsV2  float64 `json:"geomean_speedup_vs_v2"`
	TotalConflicts      int64   `json:"total_conflicts"`
	TotalPropagates     int64   `json:"total_propagates"`
	TotalRestarts       int64   `json:"total_restarts"`
	TotalDeletedClauses int64   `json:"total_deleted_clauses"`
}

type BenchReport struct {
	Schema        string            `json:"schema"`
	TimestampUTC  string            `json:"timestamp_utc"`
	Host          HostInfo          `json:"host"`
	ExternalTools map[string]string `json:"external_tools"`
	TimeoutSec    float64           `json:"timeout_sec"`
	Modes         []ModeSummary     `json:"modes"`
	Runs          []BenchRow        `json:"runs"`
}

func benchmarkInstances() []benchInstance {
	return []benchInstance{
		// Pigeonhole Principle
		{Name: "PHP(4,3)", Family: "PHP", Expected: "UNSAT", Build: func() (sat.CNF, error) { return sat.PHP(4, 3), nil }},
		{Name: "PHP(5,4)", Family: "PHP", Expected: "UNSAT", Build: func() (sat.CNF, error) { return sat.PHP(5, 4), nil }},
		{Name: "PHP(6,5)", Family: "PHP", Expected: "UNSAT", Build: func() (sat.CNF, error) { return sat.PHP(6, 5), nil }},
		{Name: "PHP(7,6)", Family: "PHP", Expected: "UNSAT", Build: func() (sat.CNF, error) { return sat.PHP(7, 6), nil }},

		// Ramsey Numbers
		{Name: "R(3,3)_K5", Family: "Ramsey", Expected: "SAT", Build: func() (sat.CNF, error) { f, _ := sat.RamseyCNF(5, 3, 3); return f, nil }},
		{Name: "R(3,3)_K6", Family: "Ramsey", Expected: "UNSAT", Build: func() (sat.CNF, error) { f, _ := sat.RamseyCNF(6, 3, 3); return f, nil }},
		{Name: "R(3,4)_K8", Family: "Ramsey", Expected: "SAT", Build: func() (sat.CNF, error) { f, _ := sat.RamseyCNF(8, 3, 4); return f, nil }},
		{Name: "R(3,4)_K9", Family: "Ramsey", Expected: "UNSAT", Build: func() (sat.CNF, error) { f, _ := sat.RamseyCNF(9, 3, 4); return f, nil }},

		// Schur Numbers (raw, no symmetry breaking)
		{Name: "Schur_S2_n4", Family: "Schur", Expected: "SAT", Build: func() (sat.CNF, error) { return sat.SchurCNF(4, 2, false, false), nil }},
		{Name: "Schur_S2_n5", Family: "Schur", Expected: "UNSAT", Build: func() (sat.CNF, error) { return sat.SchurCNF(5, 2, false, false), nil }},
		{Name: "Schur_S3_n13", Family: "Schur", Expected: "SAT", Build: func() (sat.CNF, error) { return sat.SchurCNF(13, 3, false, false), nil }},
		{Name: "Schur_S3_n14", Family: "Schur", Expected: "UNSAT", Build: func() (sat.CNF, error) { return sat.SchurCNF(14, 3, false, false), nil }},

		// van der Waerden Numbers
		{Name: "W(2,3)_n8", Family: "VdW", Expected: "SAT", Build: func() (sat.CNF, error) { return sat.VanDerWaerdenCNF(8, 2, 3), nil }},
		{Name: "W(2,3)_n9", Family: "VdW", Expected: "UNSAT", Build: func() (sat.CNF, error) { return sat.VanDerWaerdenCNF(9, 2, 3), nil }},
		{Name: "w(2;3,4)_n17", Family: "VdW", Expected: "SAT", Build: func() (sat.CNF, error) { return sat.VanDerWaerdenAsymCNF(17, []int{3, 4}), nil }},
		{Name: "w(2;3,4)_n18", Family: "VdW", Expected: "UNSAT", Build: func() (sat.CNF, error) { return sat.VanDerWaerdenAsymCNF(18, []int{3, 4}), nil }},
		{Name: "W(2;3,6)_n31", Family: "VdW", Expected: "SAT", Build: func() (sat.CNF, error) { return sat.VanDerWaerdenAsymCNF(31, []int{3, 6}), nil }},
		{Name: "W(2;3,6)_n32", Family: "VdW", Expected: "UNSAT", Build: func() (sat.CNF, error) { return sat.VanDerWaerdenAsymCNF(32, []int{3, 6}), nil }},
		{Name: "W(2;4,4)_n34", Family: "VdW", Expected: "SAT", Build: func() (sat.CNF, error) { return sat.VanDerWaerdenAsymCNF(34, []int{4, 4}), nil }},
		{Name: "W(2;4,4)_n35", Family: "VdW", Expected: "UNSAT", Build: func() (sat.CNF, error) { return sat.VanDerWaerdenAsymCNF(35, []int{4, 4}), nil }},

		// Weak 3-color Rado representatives (distinct x,y,z; raw, no symmetry breaking)
		{Name: "WR3(x+y=z)_n24", Family: "WR3", Expected: "UNSAT", Build: func() (sat.CNF, error) {
			return sat.GeneralizedRadoCNF(24, 3, 1, 1, 1, 0, true, false)
		}},
		{Name: "WR3(x+2y=3z)_n29", Family: "WR3", Expected: "UNSAT", Build: func() (sat.CNF, error) {
			return sat.GeneralizedRadoCNF(29, 3, 1, 2, 3, 0, true, false)
		}},
		{Name: "WR3(x+y+10=z)_n152", Family: "WR3", Expected: "UNSAT", Build: func() (sat.CNF, error) {
			return sat.GeneralizedRadoCNF(152, 3, 1, 1, 1, 10, true, false)
		}},
	}
}

func solverConfigs() []solverConfig {
	return []solverConfig{
		{Mode: "v2", Depth: 0, Workers: 1, SATMode: "v2", Restart: "luby", IsCnC: false},
		{Mode: "v3-glucose", Depth: 0, Workers: 1, SATMode: "v3", Restart: "glucose", IsCnC: false},
		{Mode: "v3-luby", Depth: 0, Workers: 1, SATMode: "v3", Restart: "luby", IsCnC: false},
		{Mode: "v3-cnc", Depth: defaultCnCDepth, Workers: 1, SATMode: "v3", Restart: "glucose", IsCnC: true},
		{Mode: "v3-cnc", Depth: defaultCnCDepth, Workers: 2, SATMode: "v3", Restart: "glucose", IsCnC: true},
		{Mode: "v3-cnc", Depth: defaultCnCDepth, Workers: 4, SATMode: "v3", Restart: "glucose", IsCnC: true},
	}
}

func modeKey(cfg solverConfig) string {
	if cfg.IsCnC {
		return fmt.Sprintf("%s(d=%d,w=%d)", cfg.Mode, cfg.Depth, cfg.Workers)
	}
	return cfg.Mode
}

func detectHostInfo() HostInfo {
	hi := HostInfo{
		OS:         runtime.GOOS,
		Arch:       runtime.GOARCH,
		NProc:      runtime.NumCPU(),
		GOMAXPROCS: runtime.GOMAXPROCS(0),
		GoVersion:  runtime.Version(),
		CGOEnabled: os.Getenv("CGO_ENABLED"),
	}
	if hi.CGOEnabled == "" {
		hi.CGOEnabled = "default"
	}
	if out, err := exec.Command("uname", "-a").Output(); err == nil {
		hi.Uname = strings.TrimSpace(string(out))
	}
	if data, err := os.ReadFile("/proc/cpuinfo"); err == nil {
		for _, line := range strings.Split(string(data), "\n") {
			if strings.HasPrefix(line, "model name") {
				if idx := strings.IndexByte(line, ':'); idx >= 0 {
					hi.CPUModel = strings.TrimSpace(line[idx+1:])
					break
				}
			}
		}
	}
	if hi.CPUModel == "" {
		hi.CPUModel = "unknown"
	}
	return hi
}

func detectExternalTools() map[string]string {
	tools := []string{"cadical", "kissat", "minisat", "drat-trim", "cake_lpr", "z3", "cvc5"}
	res := make(map[string]string, len(tools))
	for _, tool := range tools {
		if p, err := exec.LookPath(tool); err == nil {
			res[tool] = p
		} else {
			res[tool] = "absent"
		}
	}
	return res
}

func cloneRUPClauses(cs []rup.Clause) []rup.Clause {
	out := make([]rup.Clause, len(cs))
	for i, c := range cs {
		if len(c) > 0 {
			cp := make(rup.Clause, len(c))
			copy(cp, c)
			out[i] = cp
		}
	}
	return out
}

func cloneRawClauses(cs []rup.Clause) [][]int32 {
	out := make([][]int32, len(cs))
	for i, c := range cs {
		if len(c) > 0 {
			cp := make([]int32, len(c))
			copy(cp, c)
			out[i] = cp
		}
	}
	return out
}

// countDRATBytes returns the exact ASCII byte length that drat.FormatDRAT produces,
// without allocating the full formatted string.
func countDRATBytes(steps []drat.Step) int64 {
	var total int64
	var buf [32]byte
	for _, s := range steps {
		if s.Delete {
			total += 2 // "d "
		}
		for _, l := range s.Clause {
			v := int64(int(l>>1)+1) * int64(1-2*int(l&1))
			total += int64(len(strconv.AppendInt(buf[:0], v, 10))) + 1 // literal + ' '
		}
		total += 2 // "0\n"
	}
	return total
}

func runSingle(inst benchInstance, cnf sat.CNF, cfg solverConfig, timeout time.Duration) BenchRow {
	row := BenchRow{
		Instance:   inst.Name,
		Family:     inst.Family,
		Expected:   inst.Expected,
		NumVars:    cnf.NumVars,
		NumClauses: len(cnf.Clauses),
		SolverMode: cfg.Mode,
		Depth:      cfg.Depth,
		Workers:    cfg.Workers,
	}

	runtime.GC()
	ctx, cancel := context.WithTimeout(context.Background(), timeout)
	defer cancel()

	sopts := sat.SolveOptions{
		Mode:      cfg.SATMode,
		EmitProof: true,
		EmitDRAT:  true,
		Restart:   cfg.Restart,
		Ctx:       ctx,
	}

	start := time.Now()
	var res sat.Result
	if cfg.IsCnC {
		res = sat.SolveParallelCnC(cnf, sat.CnCOptions{
			Depth:     cfg.Depth,
			Workers:   cfg.Workers,
			ProofMode: sat.ProofModeRaw,
			Solve:     sopts,
			Ctx:       ctx,
		})
	} else {
		res = sat.SolveWithOptions(cnf, nil, sopts)
	}
	elapsed := time.Since(start)
	wallMS := float64(elapsed.Nanoseconds()) / 1e6

	row.WallMS = round3(wallMS)
	row.Conflicts = res.Conflicts
	if wallMS > 0 {
		row.ConflictsPerSec = round2(float64(res.Conflicts) / (wallMS / 1000.0))
	}
	row.Decisions = res.Decisions
	row.Propagates = res.Propagates
	row.Restarts = res.Restarts
	row.Learned = res.LearnedClauses
	row.Deleted = res.DeletedClauses
	row.Glue = res.GlueClauses
	row.PeakHeapBytes = res.PeakHeapBytes

	if res.Status == "UNKNOWN" {
		if ctx.Err() == context.DeadlineExceeded || elapsed >= timeout {
			row.Status = "TIMEOUT"
			row.Error = fmt.Sprintf("exceeded timeout %.0fs", timeout.Seconds())
		} else {
			row.Status = "UNKNOWN"
			row.Error = "solver returned UNKNOWN"
		}
		return row
	}

	row.Status = res.Status
	if res.Status != inst.Expected {
		row.Error = fmt.Sprintf("status mismatch: got %s want %s", res.Status, inst.Expected)
		return row
	}

	switch res.Status {
	case "SAT":
		vstart := time.Now()
		err := rup.VerifyModel(cnf.NumVars, cloneRUPClauses(cnf.Clauses), res.Model)
		row.RUPVerifyMS = round3(float64(time.Since(vstart).Nanoseconds()) / 1e6)
		if err != nil {
			row.Error = fmt.Sprintf("model verification failed: %v", err)
			return row
		}
		row.Verified = true

	case "UNSAT":
		row.ProofClauses = len(res.RUPTrace)
		row.DRATSteps = len(res.DRATTrace)
		row.DRATBytes = countDRATBytes(res.DRATTrace)

		var errs []string
		// Verify pure RUP trace.
		if len(res.RUPTrace) == 0 {
			errs = append(errs, "empty RUP trace")
		} else {
			rstart := time.Now()
			if err := rup.VerifyUNSAT(cnf.NumVars, cloneRUPClauses(cnf.Clauses), cloneRUPClauses(res.RUPTrace)); err != nil {
				errs = append(errs, fmt.Sprintf("RUP verify failed: %v", err))
			}
			row.RUPVerifyMS = round3(float64(time.Since(rstart).Nanoseconds()) / 1e6)
		}

		// Verify ASCII DRAT trace.
		if len(res.DRATTrace) == 0 {
			errs = append(errs, "empty DRAT trace")
		} else {
			dstart := time.Now()
			_, err := drat.Verify(cnf.NumVars, cloneRawClauses(cnf.Clauses), res.DRATTrace, drat.Options{
				Deadline: time.Now().Add(dratVerifyLimitSec * time.Second),
			})
			row.DRATVerifyMS = round3(float64(time.Since(dstart).Nanoseconds()) / 1e6)
			if err != nil {
				errs = append(errs, fmt.Sprintf("DRAT verify failed: %v", err))
			}
		}

		if len(errs) > 0 {
			row.Error = strings.Join(errs, "; ")
			return row
		}
		row.Verified = true
	}

	return row
}

func round2(v float64) float64 {
	return math.Round(v*100) / 100
}

func round3(v float64) float64 {
	return math.Round(v*1000) / 1000
}

func computeSummaries(cfgs []solverConfig, rows []BenchRow) []ModeSummary {
	v2ByInst := make(map[string]BenchRow)
	for _, r := range rows {
		if r.SolverMode == "v2" && r.Verified {
			v2ByInst[r.Instance] = r
		}
	}

	summaries := make([]ModeSummary, 0, len(cfgs))
	for _, cfg := range cfgs {
		key := modeKey(cfg)
		ms := ModeSummary{
			ModeKey:    key,
			SolverMode: cfg.Mode,
			Depth:      cfg.Depth,
			Workers:    cfg.Workers,
		}
		var logRatioSum float64
		for _, r := range rows {
			if r.SolverMode != cfg.Mode || r.Depth != cfg.Depth || r.Workers != cfg.Workers {
				continue
			}
			ms.TotalInstances++
			ms.TotalWallMS += r.WallMS
			ms.TotalConflicts += r.Conflicts
			ms.TotalPropagates += r.Propagates
			ms.TotalRestarts += r.Restarts
			ms.TotalDeletedClauses += r.Deleted
			switch {
			case r.Status == "TIMEOUT":
				ms.Timeouts++
			case r.Verified:
				ms.Solved++
				ms.Verified++
				if v2, ok := v2ByInst[r.Instance]; ok {
					ms.SharedWithV2Count++
					ms.SharedV2WallMS += v2.WallMS
					ms.SharedModeWallMS += r.WallMS
					v2Floor := math.Max(v2.WallMS, 0.001)
					rFloor := math.Max(r.WallMS, 0.001)
					logRatioSum += math.Log(v2Floor / rFloor)
				}
			default:
				ms.Errors++
			}
		}
		ms.TotalWallMS = round3(ms.TotalWallMS)
		ms.SharedV2WallMS = round3(ms.SharedV2WallMS)
		ms.SharedModeWallMS = round3(ms.SharedModeWallMS)
		if ms.SharedModeWallMS > 0 {
			ms.SpeedupVsV2Shared = round3(ms.SharedV2WallMS / ms.SharedModeWallMS)
		}
		if ms.SharedWithV2Count > 0 {
			ms.GeoMeanSpeedupVsV2 = round3(math.Exp(logRatioSum / float64(ms.SharedWithV2Count)))
		}
		summaries = append(summaries, ms)
	}
	return summaries
}

func writeResultsCSV(path string, rows []BenchRow) error {
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		return err
	}
	var buf bytes.Buffer
	w := csv.NewWriter(&buf)
	header := []string{
		"instance", "expected", "num_vars", "num_clauses",
		"solver_mode", "depth", "workers", "status",
		"wall_ms", "conflicts", "conflicts_per_sec",
		"decisions", "propagates", "restarts",
		"learned", "deleted", "glue", "peak_heap_bytes",
		"proof_clauses", "drat_bytes", "rup_verify_ms", "drat_verify_ms",
		"verified",
	}
	if err := w.Write(header); err != nil {
		return err
	}
	for _, r := range rows {
		rec := []string{
			r.Instance,
			r.Expected,
			strconv.Itoa(r.NumVars),
			strconv.Itoa(r.NumClauses),
			r.SolverMode,
			strconv.Itoa(r.Depth),
			strconv.Itoa(r.Workers),
			r.Status,
			strconv.FormatFloat(r.WallMS, 'f', 3, 64),
			strconv.FormatInt(r.Conflicts, 10),
			strconv.FormatFloat(r.ConflictsPerSec, 'f', 2, 64),
			strconv.FormatInt(r.Decisions, 10),
			strconv.FormatInt(r.Propagates, 10),
			strconv.FormatInt(r.Restarts, 10),
			strconv.FormatInt(r.Learned, 10),
			strconv.FormatInt(r.Deleted, 10),
			strconv.FormatInt(r.Glue, 10),
			strconv.FormatUint(r.PeakHeapBytes, 10),
			strconv.Itoa(r.ProofClauses),
			strconv.FormatInt(r.DRATBytes, 10),
			strconv.FormatFloat(r.RUPVerifyMS, 'f', 3, 64),
			strconv.FormatFloat(r.DRATVerifyMS, 'f', 3, 64),
			strconv.FormatBool(r.Verified),
		}
		if err := w.Write(rec); err != nil {
			return err
		}
	}
	w.Flush()
	if err := w.Error(); err != nil {
		return err
	}
	return os.WriteFile(path, buf.Bytes(), 0o644)
}

func writeResultsJSON(path string, report BenchReport) error {
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		return err
	}
	data, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		return err
	}
	data = append(data, '\n')
	return os.WriteFile(path, data, 0o644)
}

func TestBenchmarkEncodersSmoke(t *testing.T) {
	instances := benchmarkInstances()
	if len(instances) != 23 {
		t.Fatalf("expected 23 benchmark instances, got %d", len(instances))
	}
	built := make(map[string]sat.CNF, len(instances))
	for _, inst := range instances {
		cnf, err := inst.Build()
		if err != nil {
			t.Fatalf("build %s failed: %v", inst.Name, err)
		}
		if cnf.NumVars <= 0 || len(cnf.Clauses) == 0 {
			t.Fatalf("invalid CNF for %s: vars=%d clauses=%d", inst.Name, cnf.NumVars, len(cnf.Clauses))
		}
		built[inst.Name] = cnf
	}

	smokeNames := []string{"PHP(4,3)", "R(3,3)_K5", "R(3,3)_K6", "Schur_S2_n4", "Schur_S2_n5", "W(2,3)_n8", "W(2,3)_n9"}
	for _, inst := range instances {
		found := false
		for _, nm := range smokeNames {
			if inst.Name == nm {
				found = true
				break
			}
		}
		if !found {
			continue
		}
		row := runSingle(inst, built[inst.Name], solverConfig{
			Mode: "v3-glucose", Depth: 0, Workers: 1, SATMode: "v3", Restart: "glucose",
		}, 5*time.Second)
		if !row.Verified {
			t.Fatalf("smoke %s failed: status=%s err=%s", inst.Name, row.Status, row.Error)
		}
	}
}

func TestSATBenchmarkSuite(t *testing.T) {
	if os.Getenv("NOETHER_RUN_BENCH") != "1" {
		t.Skip("set NOETHER_RUN_BENCH=1 (or run ./benchmarks/run_benchmarks.sh) to execute full benchmark suite")
	}

	timeoutSec := float64(defaultTimeoutSec)
	if env := os.Getenv("NOETHER_BENCH_TIMEOUT_SEC"); env != "" {
		parsed, err := strconv.ParseFloat(env, 64)
		if err != nil || parsed <= 0 {
			t.Fatalf("invalid NOETHER_BENCH_TIMEOUT_SEC=%q", env)
		}
		timeoutSec = parsed
	}
	timeout := time.Duration(timeoutSec * float64(time.Second))

	outDir := os.Getenv("NOETHER_BENCH_OUT_DIR")
	if outDir == "" {
		outDir = "."
	}

	host := detectHostInfo()
	extTools := detectExternalTools()
	instances := benchmarkInstances()
	cfgs := solverConfigs()

	t.Logf("Host: %s | CPU: %s | nproc=%d | gomaxprocs=%d | Go=%s",
		host.Uname, host.CPUModel, host.NProc, host.GOMAXPROCS, host.GoVersion)
	toolNames := make([]string, 0, len(extTools))
	for k := range extTools {
		toolNames = append(toolNames, k)
	}
	sort.Strings(toolNames)
	var toolSummary []string
	for _, k := range toolNames {
		toolSummary = append(toolSummary, fmt.Sprintf("%s=%s", k, extTools[k]))
	}
	t.Logf("External tools: %s", strings.Join(toolSummary, ", "))
	t.Logf("Running %d instances x %d modes (timeout=%.0fs/run)...", len(instances), len(cfgs), timeoutSec)

	rows := make([]BenchRow, 0, len(instances)*len(cfgs))
	var hardFailures []string

	for _, inst := range instances {
		cnf, err := inst.Build()
		if err != nil {
			t.Fatalf("build %s failed: %v", inst.Name, err)
		}
		for _, cfg := range cfgs {
			row := runSingle(inst, cnf, cfg, timeout)
			rows = append(rows, row)
			t.Logf("%-20s %-18s status=%-7s wall=%8.3fms conf=%7d c/s=%10.1f proof=%6d drat=%8dB rup_v=%6.3fms drat_v=%7.3fms ok=%t %s",
				row.Instance, modeKey(cfg), row.Status, row.WallMS, row.Conflicts, row.ConflictsPerSec,
				row.ProofClauses, row.DRATBytes, row.RUPVerifyMS, row.DRATVerifyMS, row.Verified, row.Error)
			if row.Status != "TIMEOUT" && !row.Verified {
				hardFailures = append(hardFailures, fmt.Sprintf("%s [%s]: status=%s err=%s", row.Instance, modeKey(cfg), row.Status, row.Error))
			}
		}
	}

	summaries := computeSummaries(cfgs, rows)
	report := BenchReport{
		Schema:        benchSchemaVersion,
		TimestampUTC:  time.Now().UTC().Format(time.RFC3339),
		Host:          host,
		ExternalTools: extTools,
		TimeoutSec:    timeoutSec,
		Modes:         summaries,
		Runs:          rows,
	}

	csvPath := filepath.Join(outDir, "results.csv")
	jsonPath := filepath.Join(outDir, "results.json")
	if err := writeResultsCSV(csvPath, rows); err != nil {
		t.Fatalf("write %s: %v", csvPath, err)
	}
	if err := writeResultsJSON(jsonPath, report); err != nil {
		t.Fatalf("write %s: %v", jsonPath, err)
	}

	t.Logf("=== SUMMARY BY SOLVER MODE ===")
	for _, s := range summaries {
		t.Logf("%-18s solved=%2d/%2d timeouts=%2d errors=%d wall=%9.3fms shared_vs_v2=%2d speedup=%.3fx geomean=%.3fx conflicts=%d deleted=%d",
			s.ModeKey, s.Verified, s.TotalInstances, s.Timeouts, s.Errors, s.TotalWallMS,
			s.SharedWithV2Count, s.SpeedupVsV2Shared, s.GeoMeanSpeedupVsV2, s.TotalConflicts, s.TotalDeletedClauses)
	}
	t.Logf("Wrote %s and %s (%d rows)", csvPath, jsonPath, len(rows))

	if len(hardFailures) > 0 {
		t.Fatalf("benchmark verification/correctness failures:\n%s", strings.Join(hardFailures, "\n"))
	}
}

func BenchmarkSATv3(b *testing.B) {
	cases := []struct {
		name string
		cnf  sat.CNF
	}{
		{"PHP(5,4)", sat.PHP(5, 4)},
		{"R(3,3)_K6", func() sat.CNF { f, _ := sat.RamseyCNF(6, 3, 3); return f }()},
		{"Schur_S3_n14", sat.SchurCNF(14, 3, false, false)},
		{"W(2,3)_n9", sat.VanDerWaerdenCNF(9, 2, 3)},
	}
	for _, tc := range cases {
		b.Run(tc.name, func(b *testing.B) {
			b.ReportAllocs()
			for i := 0; i < b.N; i++ {
				res := sat.SolveWithOptions(tc.cnf, nil, sat.SolveOptions{
					Mode:      "v3",
					Restart:   "glucose",
					EmitProof: false,
				})
				if res.Status != "UNSAT" {
					b.Fatalf("%s: expected UNSAT, got %s", tc.name, res.Status)
				}
			}
		})
	}
}
