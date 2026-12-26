package vade

import (
	"bufio"
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"sync"
	"time"

	"noether/internal/drat"
	"noether/internal/kernel"
)

const (
	defaultLeanCheckTimeout   = 60 * time.Second
	defaultLeanAuditTimeout   = 5 * time.Minute
	defaultLeanCompileTimeout = 120 * time.Second
	defaultDratTrimTimeout    = 60 * time.Second
)

// runSubprocessWithTimeout runs bin with a hard deadline, placing it in its own
// process group on Unix and killing the group (or process) on timeout or cancellation.
func runSubprocessWithTimeout(ctx context.Context, timeout time.Duration, bin string, args []string, stdin io.Reader, env []string) ([]byte, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if timeout <= 0 {
		timeout = defaultLeanCheckTimeout
	}
	runCtx, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()

	cmd := exec.CommandContext(runCtx, bin, args...)
	cmd.Stdin = stdin
	if env != nil {
		cmd.Env = env
	}
	configureSubprocessGroup(cmd)
	cmd.WaitDelay = 3 * time.Second

	out, err := cmd.CombinedOutput()
	if errors.Is(runCtx.Err(), context.DeadlineExceeded) {
		if errors.Is(ctx.Err(), context.DeadlineExceeded) {
			return out, fmt.Errorf("subprocess %s timed out (caller deadline): %w", filepath.Base(bin), context.DeadlineExceeded)
		}
		return out, fmt.Errorf("subprocess %s timed out after %s: %w", filepath.Base(bin), timeout, context.DeadlineExceeded)
	}
	if errors.Is(runCtx.Err(), context.Canceled) {
		return out, fmt.Errorf("subprocess %s canceled: %w", filepath.Base(bin), context.Canceled)
	}
	return out, err
}

const genesisHash = "0000000000000000000000000000000000000000000000000000000000000000"

// Ledger manages an append-only, SHA-256-chained JSONL discovery ledger.
type Ledger struct {
	mu       sync.Mutex
	path     string
	seq      int
	lastHash string
	entries  []LedgerEntry
}

// OpenLedger opens an existing ledger (verifying its hash chain) or initializes a new one.
func OpenLedger(path string) (*Ledger, error) {
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		return nil, fmt.Errorf("vade: mkdir ledger dir: %w", err)
	}
	l := &Ledger{
		path:     path,
		lastHash: genesisHash,
	}
	if _, err := os.Stat(path); os.IsNotExist(err) {
		return l, nil
	}
	entries, err := LoadLedger(path)
	if err != nil {
		return nil, err
	}
	if err := VerifyHashChain(entries); err != nil {
		return nil, fmt.Errorf("vade: existing ledger corrupt: %w", err)
	}
	l.entries = entries
	if len(entries) > 0 {
		last := entries[len(entries)-1]
		l.seq = last.Seq
		l.lastHash = last.EntryHash
	}
	return l, nil
}

// Path returns the ledger file path.
func (l *Ledger) Path() string { return l.path }

// Entries returns a copy of all recorded entries.
func (l *Ledger) Entries() []LedgerEntry {
	l.mu.Lock()
	defer l.mu.Unlock()
	out := make([]LedgerEntry, len(l.entries))
	copy(out, l.entries)
	return out
}

// Append stamps sequence number, timestamp, PrevHash, and EntryHash, and persists to disk.
func (l *Ledger) Append(e LedgerEntry) (LedgerEntry, error) {
	l.mu.Lock()
	defer l.mu.Unlock()

	l.seq++
	e.Seq = l.seq
	if e.Timestamp == "" {
		e.Timestamp = time.Now().UTC().Format(time.RFC3339)
	}
	e.PrevHash = l.lastHash
	e.EntryHash = ""
	h, err := ComputeEntryHash(e)
	if err != nil {
		return LedgerEntry{}, err
	}
	e.EntryHash = h

	line, err := json.Marshal(e)
	if err != nil {
		return LedgerEntry{}, fmt.Errorf("vade: marshal ledger entry: %w", err)
	}
	f, err := os.OpenFile(l.path, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o644)
	if err != nil {
		return LedgerEntry{}, fmt.Errorf("vade: open ledger: %w", err)
	}
	_, werr := f.Write(append(line, '\n'))
	cerr := f.Close()
	if werr != nil {
		return LedgerEntry{}, fmt.Errorf("vade: write ledger: %w", werr)
	}
	if cerr != nil {
		return LedgerEntry{}, fmt.Errorf("vade: close ledger: %w", cerr)
	}

	l.lastHash = e.EntryHash
	l.entries = append(l.entries, e)
	return e, nil
}

// ComputeEntryHash computes the canonical SHA-256 hash of a LedgerEntry with EntryHash cleared.
func ComputeEntryHash(e LedgerEntry) (string, error) {
	e.EntryHash = ""
	b, err := json.Marshal(e)
	if err != nil {
		return "", fmt.Errorf("vade: hash marshal: %w", err)
	}
	sum := sha256.Sum256(b)
	return hex.EncodeToString(sum[:]), nil
}

// HashFile returns the hex SHA-256 digest of a file on disk.
func HashFile(path string) (string, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return "", err
	}
	sum := sha256.Sum256(data)
	return hex.EncodeToString(sum[:]), nil
}

// LoadLedger parses all entries from a JSONL ledger file.
func LoadLedger(path string) ([]LedgerEntry, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, fmt.Errorf("vade: open ledger %q: %w", path, err)
	}
	defer f.Close()

	var entries []LedgerEntry
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 64*1024), 16*1024*1024)
	lineNo := 0
	for sc.Scan() {
		lineNo++
		txt := strings.TrimSpace(sc.Text())
		if txt == "" {
			continue
		}
		var e LedgerEntry
		if err := json.Unmarshal([]byte(txt), &e); err != nil {
			return nil, fmt.Errorf("vade: ledger line %d invalid JSON: %w", lineNo, err)
		}
		entries = append(entries, e)
	}
	if err := sc.Err(); err != nil {
		return nil, fmt.Errorf("vade: scan ledger: %w", err)
	}
	return entries, nil
}

// VerifyHashChain checks sequence monotonicity, PrevHash linkage, and EntryHash integrity.
func VerifyHashChain(entries []LedgerEntry) error {
	prev := genesisHash
	for i, e := range entries {
		if e.Seq != i+1 {
			return fmt.Errorf("entry %d has seq=%d (want %d)", i, e.Seq, i+1)
		}
		if e.PrevHash != prev {
			return fmt.Errorf("entry seq=%d prev_hash mismatch (got %q want %q)", e.Seq, e.PrevHash, prev)
		}
		want, err := ComputeEntryHash(e)
		if err != nil {
			return err
		}
		if e.EntryHash != want {
			return fmt.Errorf("entry seq=%d entry_hash mismatch (tampered record)", e.Seq)
		}
		prev = e.EntryHash
	}
	return nil
}

// AuditLedger independently verifies the hash chain, every artifact's SHA-256 digest,
// and optionally re-checks every DRAT proof (via frozen internal/drat + optional drat-trim)
// and every Lean 4 theorem (zero sorry, zero native_decide, standard axioms only).
func AuditLedger(path string, opts AuditOptions) (*AuditReport, error) {
	rep := &AuditReport{LedgerPath: path}
	entries, err := LoadLedger(path)
	if err != nil {
		return nil, err
	}
	rep.EntriesChecked = len(entries)
	if err := VerifyHashChain(entries); err != nil {
		rep.Errors = append(rep.Errors, "hash chain: "+err.Error())
		return rep, nil
	}
	rep.HashChainOK = true

	baseDir := opts.BaseDir
	if baseDir == "" {
		baseDir = filepath.Dir(path)
	}

	resolve := func(p string) string {
		if filepath.IsAbs(p) {
			return p
		}
		return filepath.Join(baseDir, p)
	}

	dratTrim := opts.DratTrimBin
	if dratTrim == "" && opts.CrossCheck {
		if p, err := exec.LookPath("drat-trim"); err == nil {
			dratTrim = p
		}
	}
	leanBin := opts.LeanBin
	if leanBin == "" && opts.CheckLean {
		if p, err := exec.LookPath("lean"); err == nil {
			leanBin = p
		}
	}

	for _, e := range entries {
		var cnfPath, dratPath, leanPath string
		var certPaths []string
		for rel, wantHash := range e.Artifacts {
			full := resolve(rel)
			gotHash, herr := HashFile(full)
			if herr != nil {
				rep.Errors = append(rep.Errors, fmt.Sprintf("seq %d missing artifact %q: %v", e.Seq, rel, herr))
				continue
			}
			rep.ArtifactsChecked++
			if gotHash != wantHash {
				rep.Errors = append(rep.Errors, fmt.Sprintf("seq %d artifact %q digest mismatch", e.Seq, rel))
				continue
			}
			switch {
			case strings.HasSuffix(rel, ".drat"):
				dratPath = full
			case strings.HasSuffix(rel, ".cnf") && strings.Contains(rel, "unsat") || strings.HasSuffix(rel, "core.cnf"):
				cnfPath = full
			case strings.HasSuffix(rel, ".lean"):
				leanPath = full
			case strings.HasSuffix(rel, ".cert.json"):
				certPaths = append(certPaths, full)
			}
		}

		for _, cp := range certPaths {
			cert, rerr := kernel.ReadJSON(cp)
			if rerr != nil {
				rep.Errors = append(rep.Errors, fmt.Sprintf("seq %d cert read failed %q: %v", e.Seq, cp, rerr))
				continue
			}
			if verr := kernel.Verify(cert); verr != nil {
				rep.Errors = append(rep.Errors, fmt.Sprintf("seq %d kernel cert check failed %q: %v", e.Seq, cp, verr))
			} else {
				rep.CertsChecked++
			}
		}

		// Pair DRAT with its matching .cnf (same stem).
		if opts.CheckDRAT && dratPath != "" {
			stemCNF := strings.TrimSuffix(dratPath, ".drat") + ".cnf"
			if _, serr := os.Stat(stemCNF); serr == nil {
				cnfPath = stemCNF
			}
			if cnfPath == "" {
				rep.Errors = append(rep.Errors, fmt.Sprintf("seq %d drat %q has no matching .cnf", e.Seq, dratPath))
			} else if err := verifyDRATPairTCB(cnfPath, dratPath, dratTrim); err != nil {
				rep.Errors = append(rep.Errors, fmt.Sprintf("seq %d drat check failed: %v", e.Seq, err))
			} else {
				rep.DRATChecked++
			}
		}

		if opts.CheckLean && leanPath != "" {
			if err := VerifyLeanPurity(leanPath); err != nil {
				rep.Errors = append(rep.Errors, fmt.Sprintf("seq %d lean purity failed: %v", e.Seq, err))
			} else if leanBin != "" {
				if _, err := runLeanCheckWithTimeout(context.Background(), defaultLeanAuditTimeout, leanBin, leanPath, ""); err != nil {
					rep.Errors = append(rep.Errors, fmt.Sprintf("seq %d lean kernel check failed: %v", e.Seq, err))
				} else {
					rep.LeanChecked++
				}
			}
		}
	}

	rep.Valid = rep.HashChainOK && len(rep.Errors) == 0
	return rep, nil
}

func verifyDRATPairTCB(cnfPath, dratPath, dratTrimBin string) error {
	cnfBytes, err := os.ReadFile(cnfPath)
	if err != nil {
		return err
	}
	dratBytes, err := os.ReadFile(dratPath)
	if err != nil {
		return err
	}
	numVars, clauses, err := drat.ParseDIMACS(bytes.NewReader(cnfBytes), drat.Options{})
	if err != nil {
		return fmt.Errorf("parse DIMACS: %w", err)
	}
	steps, err := drat.ParseDRAT(bytes.NewReader(dratBytes), numVars, drat.Options{})
	if err != nil {
		return fmt.Errorf("parse DRAT: %w", err)
	}
	res, err := drat.Verify(numVars, clauses, steps, drat.Options{})
	if err != nil || !res.Valid {
		return fmt.Errorf("TCB internal/drat rejected proof: %v", err)
	}
	if dratTrimBin != "" {
		out, err := runSubprocessWithTimeout(context.Background(), defaultDratTrimTimeout, dratTrimBin, []string{cnfPath, dratPath}, nil, nil)
		if err != nil || !strings.Contains(string(out), "s VERIFIED") {
			return fmt.Errorf("drat-trim rejected proof: %v (%s)", err, strings.TrimSpace(string(out)))
		}
	}
	return nil
}

var (
	reSorry        = regexp.MustCompile(`\bsorry\b`)
	reSorryAx      = regexp.MustCompile(`\bsorryAx\b`)
	reAdmit        = regexp.MustCompile(`\badmit\b`)
	reNativeDecide = regexp.MustCompile(`\bnative_decide\b`)
	reAxiom        = regexp.MustCompile(`\baxiom\b`)
)

// VerifyLeanPurity rejects any Lean 4 file whose non-comment code uses forbidden
// escape tokens (`sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`) or has
// malformed comments/strings/guillemets.
func VerifyLeanPurity(leanPath string) error {
	data, err := os.ReadFile(leanPath)
	if err != nil {
		return err
	}
	norm := strings.ReplaceAll(string(data), "\r\n", "\n")
	code, err := StripLeanComments(norm)
	if err != nil {
		return fmt.Errorf("lean lexical check failed in %s: %w", leanPath, err)
	}
	for _, chk := range []struct {
		name string
		re   *regexp.Regexp
	}{
		{"sorry", reSorry},
		{"sorryAx", reSorryAx},
		{"admit", reAdmit},
		{"native_decide", reNativeDecide},
		{"axiom", reAxiom},
	} {
		if chk.re.MatchString(code) {
			return fmt.Errorf("forbidden `%s` in %s", chk.name, leanPath)
		}
	}
	return nil
}

// RunLeanCheck type-checks leanPath with leanBin and optionally audits `#print axioms <symbol>`.
// Fails on any Lean error, warning, sorryAx, Lean.ofReduceBool, Lean.trustCompiler, non-standard axiom, or timeout.
func RunLeanCheck(leanBin, leanPath, axiomSymbol string) (string, error) {
	return RunLeanCheckContext(context.Background(), leanBin, leanPath, axiomSymbol)
}

// RunLeanCheckContext is like RunLeanCheck, additionally honoring ctx and
// enforcing a hard per-call Lean timeout with process-group cleanup.
func RunLeanCheckContext(ctx context.Context, leanBin, leanPath, axiomSymbol string) (string, error) {
	return runLeanCheckWithTimeout(ctx, defaultLeanCheckTimeout, leanBin, leanPath, axiomSymbol)
}

func runLeanCheckWithTimeout(ctx context.Context, timeout time.Duration, leanBin, leanPath, axiomSymbol string) (string, error) {
	if err := VerifyLeanPurity(leanPath); err != nil {
		return "", err
	}
	if axiomSymbol != "" {
		if err := ValidateLeanQualifiedIdent(axiomSymbol); err != nil {
			return "", fmt.Errorf("invalid axiom symbol %q: %w", axiomSymbol, err)
		}
	}
	src, err := os.ReadFile(leanPath)
	if err != nil {
		return "", err
	}
	var input bytes.Buffer
	input.Write(src)
	if axiomSymbol != "" {
		fmt.Fprintf(&input, "\n#print axioms %s\n", axiomSymbol)
	}
	outBytes, runErr := runSubprocessWithTimeout(ctx, timeout, leanBin, []string{"--stdin"}, &input, nil)
	out := strings.TrimSpace(string(outBytes))
	if runErr != nil {
		return out, fmt.Errorf("lean failed: %w\n%s", runErr, out)
	}
	for _, bad := range []string{"error:", "warning:", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"} {
		if strings.Contains(out, bad) {
			return out, fmt.Errorf("lean audit rejected output (%q):\n%s", bad, out)
		}
	}
	if axiomSymbol != "" {
		axiomLine, err := VerifyLeanAxiomOutput(out, axiomSymbol)
		if err != nil {
			return out, fmt.Errorf("lean axiom audit failed: %w", err)
		}
		return axiomLine, nil
	}
	return out, nil
}
