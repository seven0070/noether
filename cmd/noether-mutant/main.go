// Package main implements the zero-dependency Noether Symbiote Mutant ("Super Linux")
// runtime supervisor for pithings/unkernel guest overlays.
//
// Every artifact admission and genome mutation is strictly gated by Noether's frozen
// Trusted Computing Base (internal/kernel, internal/drat) with SHA-256 hash-chained
// provenance and atomic rollback on verification failure or regression.
package main

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"math/rand"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"time"

	"noether/internal/drat"
	"noether/internal/kernel"
)

const (
	defaultRoot = "/var/noether"
	genesisHash = "0000000000000000000000000000000000000000000000000000000000000000"
	exitOK      = 0
	exitReject  = 1
	exitUsage   = 2
)

// Genome holds the evolvable runtime hyperparameters of the Symbiote Mutant overlay.
type Genome struct {
	Generation        int      `json:"generation"`
	GenomeHash        string   `json:"genome_hash"`
	ParentHash        string   `json:"parent_hash"`
	CubeDepth         int      `json:"cube_depth"`
	SymmetryMode      string   `json:"symmetry_mode"`
	WorkerConcurrency int      `json:"worker_concurrency"`
	HSPSensoryCap     float64  `json:"hsp_sensory_cap"`
	CaudalHalfLifeSec float64  `json:"caudal_half_life_sec"`
	Fitness           float64  `json:"fitness"`
	Capabilities      []string `json:"capabilities"`
	UpdatedAt         string   `json:"updated_at"`
}

// LedgerEntry is a tamper-evident SHA-256 hash-chained record in <root>/ledger/mutant.jsonl.
type LedgerEntry struct {
	Seq        int    `json:"seq"`
	Timestamp  string `json:"timestamp"`
	Action     string `json:"action"`
	Generation int    `json:"generation"`
	GenomeHash string `json:"genome_hash"`
	Artifact   string `json:"artifact,omitempty"`
	Digest     string `json:"digest,omitempty"`
	Detail     string `json:"detail"`
	PrevHash   string `json:"prev_hash"`
	EntryHash  string `json:"entry_hash"`
}

// Receipt records a verified artifact promoted into <root>/verified/.
type Receipt struct {
	Kind       string  `json:"kind"`
	Status     string  `json:"status"`
	SourceFile string  `json:"source_file"`
	StoredFile string  `json:"stored_file"`
	SHA256     string  `json:"sha256"`
	DRATFile   string  `json:"drat_file,omitempty"`
	DRATSHA256 string  `json:"drat_sha256,omitempty"`
	TCBDigest  string  `json:"tcb_digest,omitempty"`
	ElapsedMs  float64 `json:"elapsed_ms"`
	RecordedAt string  `json:"recorded_at"`
	Error      string  `json:"error,omitempty"`
}

// CubeSpec describes one deterministic cube-and-conquer work unit for workerd dispatch.
type CubeSpec struct {
	CubeIndex     int    `json:"cube_index"`
	AssignmentHex string `json:"assignment_hex"`
	SymmetryMode  string `json:"symmetry_mode"`
	CubeDepth     int    `json:"cube_depth"`
}

// SwarmPlan is emitted by `swarm-plan` for dispatch to the workerd NeuroVaultBrain DO.
type SwarmPlan struct {
	TaskID     string     `json:"task_id"`
	Family     string     `json:"family"`
	Cubes      int        `json:"cubes"`
	GenomeHash string     `json:"genome_hash"`
	Generation int        `json:"generation"`
	CreatedAt  string     `json:"created_at"`
	CubeSpecs  []CubeSpec `json:"cube_specs"`
}

// SwarmTaskSlice describes one deterministic task unit assigned to a mega-swarm agent.
type SwarmTaskSlice struct {
	TaskID        string `json:"task_id"`
	TaskIndex     int    `json:"task_index"`
	AssignmentHex string `json:"assignment_hex"`
	SymmetryMode  string `json:"symmetry_mode"`
	CubeDepth     int    `json:"cube_depth"`
}

// AgentAssignment describes one V8 isolate / Linux root agent and its assigned tasks.
type AgentAssignment struct {
	AgentID         string           `json:"agent_id"`
	Index           int              `json:"index"`
	V8IsolateID     string           `json:"v8_isolate_id"`
	LinuxRootSuffix string           `json:"linux_root_suffix"`
	MonitorID       string           `json:"monitor_id"`
	Tasks           []SwarmTaskSlice `json:"tasks"`
}

// MegaSwarmPlan is emitted by `mega-plan` for Noether-mastered N-agent dispatch.
type MegaSwarmPlan struct {
	PlanID       string            `json:"plan_id"`
	Master       string            `json:"master"`
	N            int               `json:"n"`
	Family       string            `json:"family"`
	MonitorMode  string            `json:"monitor_mode"`
	MonitorCount int               `json:"monitor_count"`
	TotalTasks   int               `json:"total_tasks"`
	GenomeHash   string            `json:"genome_hash"`
	Generation   int               `json:"generation"`
	CreatedAt    string            `json:"created_at"`
	Assignments  []AgentAssignment `json:"assignments"`
}

type statusReport struct {
	Root        string  `json:"root"`
	Generation  int     `json:"generation"`
	GenomeHash  string  `json:"genome_hash"`
	Fitness     float64 `json:"fitness"`
	Verified    int     `json:"verified"`
	Quarantined int     `json:"quarantined"`
	LedgerCount int     `json:"ledger_entries"`
	LedgerHead  string  `json:"ledger_head"`
}

type auditReport struct {
	Valid         bool   `json:"valid"`
	Root          string `json:"root"`
	LedgerEntries int    `json:"ledger_entries"`
	LedgerHead    string `json:"ledger_head"`
	ReceiptsCheck int    `json:"receipts_checked"`
	Error         string `json:"error,omitempty"`
}

type evolveStep struct {
	Attempt        int     `json:"attempt"`
	CandidateHash  string  `json:"candidate_hash"`
	TCBPass        bool    `json:"tcb_pass"`
	CandidateScore float64 `json:"candidate_score"`
	Promoted       bool    `json:"promoted"`
	Reason         string  `json:"reason"`
}

type evolveReport struct {
	OK         bool         `json:"ok"`
	Generation int          `json:"generation"`
	GenomeHash string       `json:"genome_hash"`
	Fitness    float64      `json:"fitness"`
	Promoted   int          `json:"promoted"`
	Rollbacks  int          `json:"rollbacks"`
	Steps      []evolveStep `json:"steps"`
}

func main() {
	os.Exit(run(os.Args[1:], os.Stdout, os.Stderr))
}

func run(args []string, stdout, stderr io.Writer) int {
	if len(args) < 1 {
		printUsage(stderr)
		return exitUsage
	}
	sub := args[0]
	rest := args[1:]

	switch sub {
	case "init":
		return cmdInit(rest, stdout, stderr)
	case "admit":
		return cmdAdmit(rest, stdout, stderr)
	case "evolve":
		return cmdEvolve(rest, stdout, stderr)
	case "audit":
		return cmdAudit(rest, stdout, stderr)
	case "status":
		return cmdStatus(rest, stdout, stderr)
	case "swarm-plan":
		return cmdSwarmPlan(rest, stdout, stderr)
	case "mega-plan":
		return cmdMegaPlan(rest, stdout, stderr)
	case "version":
		fmt.Fprintln(stdout, "noether-mutant 0.1.0 (symbiote super-linux supervisor)")
		return exitOK
	default:
		fmt.Fprintf(stderr, "error: unknown subcommand %q\n", sub)
		printUsage(stderr)
		return exitUsage
	}
}

func printUsage(w io.Writer) {
	fmt.Fprintln(w, "Usage:")
	fmt.Fprintln(w, "  noether-mutant init       [--root <dir>] [--json]")
	fmt.Fprintln(w, "  noether-mutant admit      [--root <dir>] (--cert <file> | --dimacs <cnf> --drat <drat>) [--json]")
	fmt.Fprintln(w, "  noether-mutant evolve     [--root <dir>] (--cert <file> | --dimacs <cnf> --drat <drat>) [--generations N] [--seed S] [--json]")
	fmt.Fprintln(w, "  noether-mutant audit      [--root <dir>] [--json]")
	fmt.Fprintln(w, "  noether-mutant status     [--root <dir>] [--json]")
	fmt.Fprintln(w, "  noether-mutant swarm-plan [--root <dir>] --family <name> [--cubes K] [--json]")
	fmt.Fprintln(w, "  noether-mutant mega-plan  [--root <dir>] --family <name> [--n N] [--mega] [--tasks T] [--monitor-mode <separate|combined>] [--json]")
}

func sha256Bytes(b []byte) string {
	sum := sha256.Sum256(b)
	return hex.EncodeToString(sum[:])
}

func sha256File(path string) (string, []byte, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return "", nil, err
	}
	return sha256Bytes(data), data, nil
}

func computeGenomeHash(g *Genome) string {
	payload := struct {
		Generation        int      `json:"generation"`
		ParentHash        string   `json:"parent_hash"`
		CubeDepth         int      `json:"cube_depth"`
		SymmetryMode      string   `json:"symmetry_mode"`
		WorkerConcurrency int      `json:"worker_concurrency"`
		HSPSensoryCap     float64  `json:"hsp_sensory_cap"`
		CaudalHalfLifeSec float64  `json:"caudal_half_life_sec"`
		Fitness           float64  `json:"fitness"`
		Capabilities      []string `json:"capabilities"`
	}{
		Generation:        g.Generation,
		ParentHash:        g.ParentHash,
		CubeDepth:         g.CubeDepth,
		SymmetryMode:      g.SymmetryMode,
		WorkerConcurrency: g.WorkerConcurrency,
		HSPSensoryCap:     g.HSPSensoryCap,
		CaudalHalfLifeSec: g.CaudalHalfLifeSec,
		Fitness:           g.Fitness,
		Capabilities:      g.Capabilities,
	}
	raw, _ := json.Marshal(payload)
	return sha256Bytes(raw)
}

func computeEntryHash(e *LedgerEntry) string {
	payload := struct {
		Seq        int    `json:"seq"`
		Timestamp  string `json:"timestamp"`
		Action     string `json:"action"`
		Generation int    `json:"generation"`
		GenomeHash string `json:"genome_hash"`
		Artifact   string `json:"artifact,omitempty"`
		Digest     string `json:"digest,omitempty"`
		Detail     string `json:"detail"`
		PrevHash   string `json:"prev_hash"`
	}{
		Seq:        e.Seq,
		Timestamp:  e.Timestamp,
		Action:     e.Action,
		Generation: e.Generation,
		GenomeHash: e.GenomeHash,
		Artifact:   e.Artifact,
		Digest:     e.Digest,
		Detail:     e.Detail,
		PrevHash:   e.PrevHash,
	}
	raw, _ := json.Marshal(payload)
	return sha256Bytes(raw)
}

func atomicWriteFile(path string, data []byte, mode os.FileMode) error {
	dir := filepath.Dir(path)
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return err
	}
	tmp, err := os.CreateTemp(dir, ".tmp-*")
	if err != nil {
		return err
	}
	tmpName := tmp.Name()
	cleanup := true
	defer func() {
		if cleanup {
			_ = os.Remove(tmpName)
		}
	}()
	if _, err := tmp.Write(data); err != nil {
		_ = tmp.Close()
		return err
	}
	if err := tmp.Chmod(mode); err != nil {
		_ = tmp.Close()
		return err
	}
	if err := tmp.Sync(); err != nil {
		_ = tmp.Close()
		return err
	}
	if err := tmp.Close(); err != nil {
		return err
	}
	if err := os.Rename(tmpName, path); err != nil {
		return err
	}
	cleanup = false
	return nil
}

func ensureDirs(root string) error {
	for _, sub := range []string{"verified", "quarantine", "genome", "ledger"} {
		if err := os.MkdirAll(filepath.Join(root, sub), 0o755); err != nil {
			return err
		}
	}
	return nil
}

func genomePath(root string) string  { return filepath.Join(root, "genome", "genome.json") }
func historyPath(root string) string { return filepath.Join(root, "genome", "history.jsonl") }
func ledgerPath(root string) string  { return filepath.Join(root, "ledger", "mutant.jsonl") }

func loadGenome(root string) (*Genome, error) {
	raw, err := os.ReadFile(genomePath(root))
	if err != nil {
		return nil, err
	}
	var g Genome
	if err := json.Unmarshal(raw, &g); err != nil {
		return nil, err
	}
	return &g, nil
}

func saveGenome(root string, g *Genome) error {
	raw, err := json.MarshalIndent(g, "", "  ")
	if err != nil {
		return err
	}
	raw = append(raw, '\n')
	return atomicWriteFile(genomePath(root), raw, 0o644)
}

func appendHistory(root string, g *Genome) error {
	line, err := json.Marshal(g)
	if err != nil {
		return err
	}
	f, err := os.OpenFile(historyPath(root), os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o644)
	if err != nil {
		return err
	}
	defer f.Close()
	_, err = f.Write(append(line, '\n'))
	return err
}

func readLedger(root string) ([]LedgerEntry, error) {
	raw, err := os.ReadFile(ledgerPath(root))
	if err != nil {
		if os.IsNotExist(err) {
			return nil, nil
		}
		return nil, err
	}
	var out []LedgerEntry
	for _, line := range strings.Split(string(raw), "\n") {
		line = strings.TrimSpace(line)
		if line == "" {
			continue
		}
		var e LedgerEntry
		if err := json.Unmarshal([]byte(line), &e); err != nil {
			return nil, fmt.Errorf("invalid ledger JSONL: %w", err)
		}
		out = append(out, e)
	}
	return out, nil
}

func appendLedger(root string, action string, g *Genome, artifact, digest, detail string) (LedgerEntry, error) {
	entries, err := readLedger(root)
	if err != nil {
		return LedgerEntry{}, err
	}
	seq := 1
	prev := genesisHash
	if len(entries) > 0 {
		last := entries[len(entries)-1]
		seq = last.Seq + 1
		prev = last.EntryHash
	}
	e := LedgerEntry{
		Seq:        seq,
		Timestamp:  time.Now().UTC().Format(time.RFC3339),
		Action:     action,
		Generation: g.Generation,
		GenomeHash: g.GenomeHash,
		Artifact:   artifact,
		Digest:     digest,
		Detail:     detail,
		PrevHash:   prev,
	}
	e.EntryHash = computeEntryHash(&e)
	line, err := json.Marshal(e)
	if err != nil {
		return LedgerEntry{}, err
	}
	f, err := os.OpenFile(ledgerPath(root), os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o644)
	if err != nil {
		return LedgerEntry{}, err
	}
	defer f.Close()
	if _, err := f.Write(append(line, '\n')); err != nil {
		return LedgerEntry{}, err
	}
	return e, nil
}

func writeJSON(w io.Writer, v any) {
	enc := json.NewEncoder(w)
	enc.SetIndent("", "  ")
	_ = enc.Encode(v)
}

func genesisGenome() Genome {
	g := Genome{
		Generation:        0,
		ParentHash:        genesisHash,
		CubeDepth:         2,
		SymmetryMode:      "wlog-lex",
		WorkerConcurrency: 2,
		HSPSensoryCap:     0.70,
		CaudalHalfLifeSec: 3600.0,
		Fitness:           1.0,
		Capabilities:      []string{"tcb-admit", "atomic-evolve", "cube-swarm", "sha256-ledger"},
		UpdatedAt:         time.Now().UTC().Format(time.RFC3339),
	}
	g.GenomeHash = computeGenomeHash(&g)
	return g
}

func verifyArtifactTCB(certPath, dimacsPath, dratPath string) (Receipt, bool) {
	start := time.Now()
	now := time.Now().UTC().Format(time.RFC3339)

	if certPath != "" {
		digest, _, err := sha256File(certPath)
		if err != nil {
			return Receipt{Kind: "cert", Status: "QUARANTINED", SourceFile: certPath, Error: err.Error(), RecordedAt: now}, false
		}
		c, err := kernel.ReadJSON(certPath)
		if err != nil {
			return Receipt{Kind: "cert", Status: "QUARANTINED", SourceFile: certPath, SHA256: digest, Error: err.Error(), RecordedAt: now}, false
		}
		if err := kernel.Verify(c); err != nil {
			return Receipt{
				Kind:       "cert",
				Status:     "QUARANTINED",
				SourceFile: certPath,
				SHA256:     digest,
				TCBDigest:  c.KernelDigestSHA256,
				ElapsedMs:  float64(time.Since(start).Microseconds()) / 1000.0,
				RecordedAt: now,
				Error:      err.Error(),
			}, false
		}
		return Receipt{
			Kind:       "cert",
			Status:     "VERIFIED",
			SourceFile: certPath,
			SHA256:     digest,
			TCBDigest:  c.KernelDigestSHA256,
			ElapsedMs:  float64(time.Since(start).Microseconds()) / 1000.0,
			RecordedAt: now,
		}, true
	}

	cnfDigest, cnfData, err := sha256File(dimacsPath)
	if err != nil {
		return Receipt{Kind: "drat", Status: "QUARANTINED", SourceFile: dimacsPath, DRATFile: dratPath, Error: err.Error(), RecordedAt: now}, false
	}
	dratDigest, dratData, err := sha256File(dratPath)
	if err != nil {
		return Receipt{Kind: "drat", Status: "QUARANTINED", SourceFile: dimacsPath, SHA256: cnfDigest, DRATFile: dratPath, Error: err.Error(), RecordedAt: now}, false
	}
	opts := drat.Options{}
	numVars, clauses, err := drat.ParseDIMACS(strings.NewReader(string(cnfData)), opts)
	if err != nil {
		return Receipt{Kind: "drat", Status: "QUARANTINED", SourceFile: dimacsPath, SHA256: cnfDigest, DRATFile: dratPath, DRATSHA256: dratDigest, Error: err.Error(), RecordedAt: now}, false
	}
	steps, err := drat.ParseDRAT(strings.NewReader(string(dratData)), numVars, opts)
	if err != nil {
		return Receipt{Kind: "drat", Status: "QUARANTINED", SourceFile: dimacsPath, SHA256: cnfDigest, DRATFile: dratPath, DRATSHA256: dratDigest, Error: err.Error(), RecordedAt: now}, false
	}
	res, err := drat.Verify(numVars, clauses, steps, opts)
	if err != nil || !res.Valid {
		msg := "DRAT proof invalid"
		if err != nil {
			msg = err.Error()
		}
		return Receipt{
			Kind:       "drat",
			Status:     "QUARANTINED",
			SourceFile: dimacsPath,
			SHA256:     cnfDigest,
			DRATFile:   dratPath,
			DRATSHA256: dratDigest,
			ElapsedMs:  float64(time.Since(start).Microseconds()) / 1000.0,
			RecordedAt: now,
			Error:      msg,
		}, false
	}
	return Receipt{
		Kind:       "drat",
		Status:     "VERIFIED",
		SourceFile: dimacsPath,
		SHA256:     cnfDigest,
		DRATFile:   dratPath,
		DRATSHA256: dratDigest,
		ElapsedMs:  float64(time.Since(start).Microseconds()) / 1000.0,
		RecordedAt: now,
	}, true
}

func cmdInit(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("init", flag.ContinueOnError)
	fs.SetOutput(stderr)
	root := fs.String("root", defaultRoot, "mutant root directory")
	jsonOut := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return exitUsage
	}
	if err := ensureDirs(*root); err != nil {
		fmt.Fprintf(stderr, "error: %v\n", err)
		return exitReject
	}
	g, err := loadGenome(*root)
	if err != nil {
		gg := genesisGenome()
		g = &gg
		if err := saveGenome(*root, g); err != nil {
			fmt.Fprintf(stderr, "error: save genesis genome: %v\n", err)
			return exitReject
		}
		if err := appendHistory(*root, g); err != nil {
			fmt.Fprintf(stderr, "error: write genome history: %v\n", err)
			return exitReject
		}
		if _, err := appendLedger(*root, "GENESIS", g, "", g.GenomeHash, "initialized Symbiote Mutant Super-Linux root"); err != nil {
			fmt.Fprintf(stderr, "error: write genesis ledger: %v\n", err)
			return exitReject
		}
	}
	if *jsonOut {
		writeJSON(stdout, g)
	} else {
		fmt.Fprintf(stdout, "noether-mutant initialized at %s (gen=%d hash=%s)\n", *root, g.Generation, g.GenomeHash[:12])
	}
	return exitOK
}

func cmdAdmit(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("admit", flag.ContinueOnError)
	fs.SetOutput(stderr)
	root := fs.String("root", defaultRoot, "mutant root directory")
	certPath := fs.String("cert", "", "path to cert/v1 or cert/v2 JSON certificate")
	dimacsPath := fs.String("dimacs", "", "path to DIMACS CNF file")
	dratPath := fs.String("drat", "", "path to ASCII DRAT proof file")
	jsonOut := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return exitUsage
	}
	hasCert := *certPath != ""
	hasDRAT := *dimacsPath != "" && *dratPath != ""
	if hasCert == hasDRAT {
		fmt.Fprintln(stderr, "error: specify either --cert or both --dimacs and --drat")
		return exitUsage
	}
	if err := ensureDirs(*root); err != nil {
		fmt.Fprintf(stderr, "error: %v\n", err)
		return exitReject
	}
	g, err := loadGenome(*root)
	if err != nil {
		gg := genesisGenome()
		g = &gg
		_ = saveGenome(*root, g)
	}

	rec, valid := verifyArtifactTCB(*certPath, *dimacsPath, *dratPath)
	bucket := "quarantine"
	action := "QUARANTINE"
	metaExt := ".reject.json"
	if valid {
		bucket = "verified"
		action = "ADMIT"
		metaExt = ".receipt.json"
	}

	srcData, err := os.ReadFile(rec.SourceFile)
	if err != nil {
		fmt.Fprintf(stderr, "error: read artifact: %v\n", err)
		return exitReject
	}
	fileDigest := rec.SHA256
	if fileDigest == "" {
		fileDigest = sha256Bytes(srcData)
		rec.SHA256 = fileDigest
	}
	storedName := fmt.Sprintf("%s_%s", fileDigest[:12], filepath.Base(rec.SourceFile))
	storedRel := filepath.Join(bucket, storedName)
	storedAbs := filepath.Join(*root, storedRel)
	if err := atomicWriteFile(storedAbs, srcData, 0o644); err != nil {
		fmt.Fprintf(stderr, "error: store artifact: %v\n", err)
		return exitReject
	}
	rec.StoredFile = storedRel

	metaPath := filepath.Join(*root, bucket, fileDigest+metaExt)
	metaBytes, _ := json.MarshalIndent(rec, "", "  ")
	if err := atomicWriteFile(metaPath, append(metaBytes, '\n'), 0o644); err != nil {
		fmt.Fprintf(stderr, "error: store receipt: %v\n", err)
		return exitReject
	}

	detail := fmt.Sprintf("%s %s (%s)", action, rec.Kind, filepath.Base(rec.SourceFile))
	if rec.Error != "" {
		detail = detail + ": " + rec.Error
	}
	if _, err := appendLedger(*root, action, g, storedRel, fileDigest, detail); err != nil {
		fmt.Fprintf(stderr, "error: append ledger: %v\n", err)
		return exitReject
	}

	if *jsonOut {
		writeJSON(stdout, rec)
	} else {
		fmt.Fprintf(stdout, "%s: %s -> %s (sha256=%s)\n", action, rec.SourceFile, storedRel, fileDigest[:12])
		if rec.Error != "" {
			fmt.Fprintf(stdout, "  reason: %s\n", rec.Error)
		}
	}
	if valid {
		return exitOK
	}
	return exitReject
}

func scoreGenome(g *Genome, elapsedMs float64) float64 {
	symBonus := 0.0
	switch g.SymmetryMode {
	case "canon-orbit":
		symBonus = 0.25
	case "lex-leader":
		symBonus = 0.18
	default:
		symBonus = 0.10
	}
	depthScore := float64(g.CubeDepth) * 0.12
	concScore := float64(g.WorkerConcurrency) * 0.06
	latencyPenalty := elapsedMs * 0.0005
	return float64(int((1.0+symBonus+depthScore+concScore-latencyPenalty)*10000)) / 10000.0
}

func mutateGenome(parent *Genome, rng *rand.Rand) Genome {
	modes := []string{"wlog-lex", "lex-leader", "canon-orbit"}
	cand := *parent
	cand.Generation = parent.Generation + 1
	cand.ParentHash = parent.GenomeHash
	cand.CubeDepth = parent.CubeDepth + rng.Intn(2)
	if cand.CubeDepth > 8 {
		cand.CubeDepth = 8
	}
	cand.WorkerConcurrency = parent.WorkerConcurrency + rng.Intn(2)
	if cand.WorkerConcurrency > 16 {
		cand.WorkerConcurrency = 16
	}
	cand.SymmetryMode = modes[rng.Intn(len(modes))]
	cand.HSPSensoryCap = 0.65 + float64(rng.Intn(20))/100.0
	cand.CaudalHalfLifeSec = 1800.0 + float64(rng.Intn(5))*900.0
	cand.Capabilities = append([]string(nil), parent.Capabilities...)
	cand.UpdatedAt = time.Now().UTC().Format(time.RFC3339)
	cand.Fitness = scoreGenome(&cand, 0)
	cand.GenomeHash = computeGenomeHash(&cand)
	return cand
}

func cmdEvolve(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("evolve", flag.ContinueOnError)
	fs.SetOutput(stderr)
	root := fs.String("root", defaultRoot, "mutant root directory")
	certPath := fs.String("cert", "", "path to cert JSON for TCB-gated evolution")
	dimacsPath := fs.String("dimacs", "", "path to DIMACS CNF file")
	dratPath := fs.String("drat", "", "path to DRAT proof file")
	gens := fs.Int("generations", 3, "number of mutation attempts")
	seed := fs.Int64("seed", 42, "deterministic PRNG seed")
	jsonOut := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return exitUsage
	}
	hasCert := *certPath != ""
	hasDRAT := *dimacsPath != "" && *dratPath != ""
	if hasCert == hasDRAT {
		fmt.Fprintln(stderr, "error: specify either --cert or both --dimacs and --drat")
		return exitUsage
	}
	if err := ensureDirs(*root); err != nil {
		fmt.Fprintf(stderr, "error: %v\n", err)
		return exitReject
	}
	current, err := loadGenome(*root)
	if err != nil {
		gg := genesisGenome()
		current = &gg
		_ = saveGenome(*root, current)
	}

	rng := rand.New(rand.NewSource(*seed))
	report := evolveReport{OK: true}
	for i := 1; i <= *gens; i++ {
		cand := mutateGenome(current, rng)
		rec, valid := verifyArtifactTCB(*certPath, *dimacsPath, *dratPath)
		candScore := scoreGenome(&cand, rec.ElapsedMs)
		cand.Fitness = candScore
		cand.GenomeHash = computeGenomeHash(&cand)

		step := evolveStep{
			Attempt:        i,
			CandidateHash:  cand.GenomeHash,
			TCBPass:        valid,
			CandidateScore: candScore,
		}

		if !valid {
			step.Promoted = false
			step.Reason = "atomic rollback: TCB verification failed (" + rec.Error + ")"
			report.Rollbacks++
			report.OK = false
			_, _ = appendLedger(*root, "ROLLBACK", current, rec.SourceFile, rec.SHA256, step.Reason)
		} else if candScore <= current.Fitness {
			step.Promoted = false
			step.Reason = fmt.Sprintf("atomic rollback: fitness %.4f <= %.4f", candScore, current.Fitness)
			report.Rollbacks++
			_, _ = appendLedger(*root, "ROLLBACK", current, rec.SourceFile, rec.SHA256, step.Reason)
		} else {
			if err := saveGenome(*root, &cand); err != nil {
				fmt.Fprintf(stderr, "error: atomic genome save failed: %v\n", err)
				return exitReject
			}
			_ = appendHistory(*root, &cand)
			current = &cand
			step.Promoted = true
			step.Reason = fmt.Sprintf("promoted gen %d (symmetry=%s depth=%d workers=%d fitness=%.4f)", cand.Generation, cand.SymmetryMode, cand.CubeDepth, cand.WorkerConcurrency, cand.Fitness)
			report.Promoted++
			_, _ = appendLedger(*root, "EVOLVE", current, rec.SourceFile, rec.SHA256, step.Reason)
		}
		report.Steps = append(report.Steps, step)
	}

	report.Generation = current.Generation
	report.GenomeHash = current.GenomeHash
	report.Fitness = current.Fitness

	if *jsonOut {
		writeJSON(stdout, report)
	} else {
		fmt.Fprintf(stdout, "evolve complete: gen=%d hash=%s fitness=%.4f promoted=%d rollbacks=%d\n",
			report.Generation, report.GenomeHash[:12], report.Fitness, report.Promoted, report.Rollbacks)
	}
	if !report.OK && report.Promoted == 0 {
		return exitReject
	}
	return exitOK
}

func cmdAudit(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("audit", flag.ContinueOnError)
	fs.SetOutput(stderr)
	root := fs.String("root", defaultRoot, "mutant root directory")
	jsonOut := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return exitUsage
	}

	entries, err := readLedger(*root)
	if err != nil {
		rep := auditReport{Valid: false, Root: *root, Error: err.Error()}
		if *jsonOut {
			writeJSON(stdout, rep)
		} else {
			fmt.Fprintf(stdout, "AUDIT FAILED: %s\n", rep.Error)
		}
		return exitReject
	}

	expectedPrev := genesisHash
	for _, e := range entries {
		if e.PrevHash != expectedPrev {
			rep := auditReport{Valid: false, Root: *root, LedgerEntries: len(entries), Error: fmt.Sprintf("prev_hash mismatch at seq %d", e.Seq)}
			if *jsonOut {
				writeJSON(stdout, rep)
			} else {
				fmt.Fprintf(stdout, "AUDIT FAILED: %s\n", rep.Error)
			}
			return exitReject
		}
		recomputed := computeEntryHash(&e)
		if recomputed != e.EntryHash {
			rep := auditReport{Valid: false, Root: *root, LedgerEntries: len(entries), Error: fmt.Sprintf("entry_hash mismatch at seq %d", e.Seq)}
			if *jsonOut {
				writeJSON(stdout, rep)
			} else {
				fmt.Fprintf(stdout, "AUDIT FAILED: %s\n", rep.Error)
			}
			return exitReject
		}
		expectedPrev = e.EntryHash
	}

	receiptsChecked := 0
	receiptPaths, _ := filepath.Glob(filepath.Join(*root, "verified", "*.receipt.json"))
	sort.Strings(receiptPaths)
	for _, rp := range receiptPaths {
		raw, err := os.ReadFile(rp)
		if err != nil {
			rep := auditReport{Valid: false, Root: *root, LedgerEntries: len(entries), Error: fmt.Sprintf("read receipt %s: %v", rp, err)}
			if *jsonOut {
				writeJSON(stdout, rep)
			} else {
				fmt.Fprintf(stdout, "AUDIT FAILED: %s\n", rep.Error)
			}
			return exitReject
		}
		var rec Receipt
		if err := json.Unmarshal(raw, &rec); err != nil {
			rep := auditReport{Valid: false, Root: *root, LedgerEntries: len(entries), Error: fmt.Sprintf("parse receipt %s: %v", rp, err)}
			if *jsonOut {
				writeJSON(stdout, rep)
			} else {
				fmt.Fprintf(stdout, "AUDIT FAILED: %s\n", rep.Error)
			}
			return exitReject
		}
		storedAbs := filepath.Join(*root, rec.StoredFile)
		gotHash, _, err := sha256File(storedAbs)
		if err != nil {
			rep := auditReport{Valid: false, Root: *root, LedgerEntries: len(entries), Error: fmt.Sprintf("missing verified artifact %s: %v", rec.StoredFile, err)}
			if *jsonOut {
				writeJSON(stdout, rep)
			} else {
				fmt.Fprintf(stdout, "AUDIT FAILED: %s\n", rep.Error)
			}
			return exitReject
		}
		if gotHash != rec.SHA256 {
			rep := auditReport{Valid: false, Root: *root, LedgerEntries: len(entries), Error: fmt.Sprintf("verified artifact tampered: %s", rec.StoredFile)}
			if *jsonOut {
				writeJSON(stdout, rep)
			} else {
				fmt.Fprintf(stdout, "AUDIT FAILED: %s\n", rep.Error)
			}
			return exitReject
		}
		receiptsChecked++
	}

	rep := auditReport{
		Valid:         true,
		Root:          *root,
		LedgerEntries: len(entries),
		LedgerHead:    expectedPrev,
		ReceiptsCheck: receiptsChecked,
	}
	if *jsonOut {
		writeJSON(stdout, rep)
	} else {
		fmt.Fprintf(stdout, "AUDIT OK: entries=%d receipts=%d head=%s\n", rep.LedgerEntries, rep.ReceiptsCheck, rep.LedgerHead[:12])
	}
	return exitOK
}

func cmdStatus(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("status", flag.ContinueOnError)
	fs.SetOutput(stderr)
	root := fs.String("root", defaultRoot, "mutant root directory")
	jsonOut := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return exitUsage
	}
	g, err := loadGenome(*root)
	if err != nil {
		fmt.Fprintf(stderr, "error: mutant not initialized at %s (run `noether-mutant init`): %v\n", *root, err)
		return exitReject
	}
	entries, _ := readLedger(*root)
	head := genesisHash
	if len(entries) > 0 {
		head = entries[len(entries)-1].EntryHash
	}
	verified, _ := filepath.Glob(filepath.Join(*root, "verified", "*.receipt.json"))
	quarantined, _ := filepath.Glob(filepath.Join(*root, "quarantine", "*.reject.json"))
	rep := statusReport{
		Root:        *root,
		Generation:  g.Generation,
		GenomeHash:  g.GenomeHash,
		Fitness:     g.Fitness,
		Verified:    len(verified),
		Quarantined: len(quarantined),
		LedgerCount: len(entries),
		LedgerHead:  head,
	}
	if *jsonOut {
		writeJSON(stdout, rep)
	} else {
		fmt.Fprintf(stdout, "Symbiote Mutant Super-Linux (%s)\n", rep.Root)
		fmt.Fprintf(stdout, "  generation:  %d (fitness=%.4f)\n", rep.Generation, rep.Fitness)
		fmt.Fprintf(stdout, "  genome_hash: %s\n", rep.GenomeHash[:12])
		fmt.Fprintf(stdout, "  verified:    %d | quarantined: %d\n", rep.Verified, rep.Quarantined)
		fmt.Fprintf(stdout, "  ledger:      %d entries (head=%s)\n", rep.LedgerCount, rep.LedgerHead[:12])
	}
	return exitOK
}

func cmdSwarmPlan(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("swarm-plan", flag.ContinueOnError)
	fs.SetOutput(stderr)
	root := fs.String("root", defaultRoot, "mutant root directory")
	family := fs.String("family", "", "problem family name (e.g. wr3_x_plus_3y_3c)")
	cubes := fs.Int("cubes", 4, "number of cube-and-conquer slices")
	jsonOut := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return exitUsage
	}
	if *family == "" || *cubes < 1 {
		fmt.Fprintln(stderr, "error: --family is required and --cubes must be >= 1")
		return exitUsage
	}
	g, err := loadGenome(*root)
	if err != nil {
		gg := genesisGenome()
		g = &gg
	}
	taskSeed := fmt.Sprintf("%s|%d|%s", *family, *cubes, g.GenomeHash)
	taskID := "swarm-" + sha256Bytes([]byte(taskSeed))[:12]

	specs := make([]CubeSpec, 0, *cubes)
	for i := 0; i < *cubes; i++ {
		h := sha256Bytes([]byte(fmt.Sprintf("%s|cube:%d", taskSeed, i)))
		specs = append(specs, CubeSpec{
			CubeIndex:     i,
			AssignmentHex: h[:16],
			SymmetryMode:  g.SymmetryMode,
			CubeDepth:     g.CubeDepth,
		})
	}
	plan := SwarmPlan{
		TaskID:     taskID,
		Family:     *family,
		Cubes:      *cubes,
		GenomeHash: g.GenomeHash,
		Generation: g.Generation,
		CreatedAt:  time.Now().UTC().Format(time.RFC3339),
		CubeSpecs:  specs,
	}
	if *jsonOut {
		writeJSON(stdout, plan)
	} else {
		writeJSON(stdout, plan)
	}
	return exitOK
}

func cmdMegaPlan(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("mega-plan", flag.ContinueOnError)
	fs.SetOutput(stderr)
	root := fs.String("root", defaultRoot, "mutant root directory")
	family := fs.String("family", "", "problem family name (e.g. wr3_x_plus_3y_3c)")
	nFlag := fs.Int("n", 0, "number of agents (0 = auto-defined by Noether in [2, 16])")
	mega := fs.Bool("mega", false, "enable mega-swarm concurrency sizing from genome")
	tasksFlag := fs.Int("tasks", 0, "total tasks to divide across N agents (<= 0 defaults to N)")
	monitorMode := fs.String("monitor-mode", "separate", "monitor mode: separate or combined")
	jsonOut := fs.Bool("json", false, "emit JSON output")
	if err := fs.Parse(args); err != nil {
		return exitUsage
	}
	if strings.TrimSpace(*family) == "" {
		fmt.Fprintln(stderr, "error: --family is required")
		return exitUsage
	}
	if *nFlag < 0 || *nFlag > 64 {
		fmt.Fprintln(stderr, "error: --n must be 0 (auto) or between 1 and 64")
		return exitUsage
	}
	if *monitorMode != "separate" && *monitorMode != "combined" {
		fmt.Fprintf(stderr, "error: invalid --monitor-mode %q (must be \"separate\" or \"combined\")\n", *monitorMode)
		return exitUsage
	}

	if err := ensureDirs(*root); err != nil {
		fmt.Fprintf(stderr, "error: %v\n", err)
		return exitReject
	}
	g, err := loadGenome(*root)
	if err != nil {
		gg := genesisGenome()
		g = &gg
		if err := saveGenome(*root, g); err != nil {
			fmt.Fprintf(stderr, "error: save genesis genome: %v\n", err)
			return exitReject
		}
	}

	resolvedN := *nFlag
	if resolvedN == 0 {
		resolvedN = 10
		if *mega && g.WorkerConcurrency > resolvedN {
			resolvedN = g.WorkerConcurrency
		}
		if resolvedN > 16 {
			resolvedN = 16
		}
		if resolvedN < 2 {
			resolvedN = 2
		}
	}

	totalTasks := *tasksFlag
	if totalTasks <= 0 {
		totalTasks = resolvedN
	}

	monitorCount := 1
	if *monitorMode == "separate" {
		monitorCount = resolvedN
	}

	seed := fmt.Sprintf("%s|%d|%d|%s|%s", *family, resolvedN, totalTasks, *monitorMode, g.GenomeHash)
	planID := "mega-" + sha256Bytes([]byte(seed))[:12]

	assignments := make([]AgentAssignment, resolvedN)
	for i := 0; i < resolvedN; i++ {
		monID := "monitor-combined"
		if *monitorMode == "separate" {
			monID = fmt.Sprintf("monitor-%d", i)
		}
		assignments[i] = AgentAssignment{
			AgentID:         fmt.Sprintf("agent-%d", i),
			Index:           i,
			V8IsolateID:     fmt.Sprintf("v8-isolate-%d", i),
			LinuxRootSuffix: fmt.Sprintf("agent-%d", i),
			MonitorID:       monID,
			Tasks:           make([]SwarmTaskSlice, 0),
		}
	}

	for taskIdx := 0; taskIdx < totalTasks; taskIdx++ {
		agentIdx := taskIdx % resolvedN
		h := sha256Bytes([]byte(fmt.Sprintf("%s|task:%d", seed, taskIdx)))
		assignments[agentIdx].Tasks = append(assignments[agentIdx].Tasks, SwarmTaskSlice{
			TaskID:        fmt.Sprintf("%s-t%d", planID, taskIdx),
			TaskIndex:     taskIdx,
			AssignmentHex: h[:16],
			SymmetryMode:  g.SymmetryMode,
			CubeDepth:     g.CubeDepth,
		})
	}

	plan := MegaSwarmPlan{
		PlanID:       planID,
		Master:       "noether",
		N:            resolvedN,
		Family:       *family,
		MonitorMode:  *monitorMode,
		MonitorCount: monitorCount,
		TotalTasks:   totalTasks,
		GenomeHash:   g.GenomeHash,
		Generation:   g.Generation,
		CreatedAt:    time.Now().UTC().Format(time.RFC3339),
		Assignments:  assignments,
	}

	detail := fmt.Sprintf("mega-plan %s family=%s n=%d tasks=%d monitor=%s", planID, *family, resolvedN, totalTasks, *monitorMode)
	if _, err := appendLedger(*root, "MEGA_PLAN", g, planID, sha256Bytes([]byte(seed)), detail); err != nil {
		fmt.Fprintf(stderr, "error: append ledger: %v\n", err)
		return exitReject
	}

	if *jsonOut {
		writeJSON(stdout, plan)
	} else {
		writeJSON(stdout, plan)
	}
	return exitOK
}
