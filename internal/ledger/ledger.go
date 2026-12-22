package ledger

import (
	"bufio"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"time"

	"noether/internal/kernel"
)

const (
	DefaultFilename = ".noether-ledger.jsonl"
	EnvVar          = "NOETHER_LEDGER"
)

// Entry captures one verified or failed Noether move so future runs can recall
// prior proofs, timings, and failure hints without expanding the minimal TCB.
type Entry struct {
	TimestampUTC string        `json:"timestamp_utc"`
	Move         string        `json:"move"`
	Target       string        `json:"target"`
	SourceSHA256 string        `json:"source_sha256,omitempty"`
	Engine       string        `json:"engine,omitempty"`
	Status       kernel.Status `json:"status"`
	ExitCode     int           `json:"exit_code"`
	ElapsedMs    float64       `json:"elapsed_ms"`
	Obligations  int           `json:"obligations,omitempty"`
	CertDigest   string        `json:"cert_digest,omitempty"`
	ErrorCode    string        `json:"error_code,omitempty"`
	Hint         string        `json:"hint,omitempty"`
}

// Summary aggregates learned experience across all recorded moves.
type Summary struct {
	LedgerPath   string         `json:"ledger_path"`
	TotalMoves   int            `json:"total_moves"`
	UniqueFiles  int            `json:"unique_files"`
	ByStatus     map[string]int `json:"by_status"`
	ByMove       map[string]int `json:"by_move"`
	TopErrors    []ErrorCount   `json:"top_errors,omitempty"`
	VerifiedWins int            `json:"verified_wins"`
	Recent       []Entry        `json:"recent,omitempty"`
}

// ErrorCount tracks recurring failure codes.
type ErrorCount struct {
	Code  string `json:"code"`
	Count int    `json:"count"`
}

// Path resolves the active ledger file path. Returns "" when disabled via NOETHER_LEDGER=off.
func Path() string {
	if v, ok := os.LookupEnv(EnvVar); ok {
		v = strings.TrimSpace(v)
		if v == "" || strings.EqualFold(v, "off") || strings.EqualFold(v, "none") || v == "0" {
			return ""
		}
		return v
	}
	return DefaultFilename
}

// FileSHA256 computes the SHA-256 hex digest of a file on disk.
func FileSHA256(path string) string {
	data, err := os.ReadFile(path)
	if err != nil {
		return ""
	}
	sum := sha256.Sum256(data)
	return hex.EncodeToString(sum[:])
}

// Record appends one move entry to the active ledger. Errors are returned for
// callers that want them; CLI callers may treat recording as best-effort.
func Record(e Entry) error {
	p := Path()
	if p == "" {
		return nil
	}
	return RecordTo(p, e)
}

// RecordTo appends one move entry to a specific JSONL file path.
func RecordTo(path string, e Entry) error {
	if e.TimestampUTC == "" {
		e.TimestampUTC = time.Now().UTC().Format(time.RFC3339Nano)
	}
	if e.Status == "" {
		e.Status = kernel.StatusUnknown
	}
	if dir := filepath.Dir(path); dir != "" && dir != "." {
		if err := os.MkdirAll(dir, 0o755); err != nil {
			return err
		}
	}
	line, err := json.Marshal(e)
	if err != nil {
		return err
	}
	f, err := os.OpenFile(path, os.O_CREATE|os.O_APPEND|os.O_WRONLY, 0o644)
	if err != nil {
		return err
	}
	defer f.Close()
	if _, err := f.Write(append(line, '\n')); err != nil {
		return err
	}
	return nil
}

// ReadAll loads all valid JSONL entries from the ledger file. Missing file yields empty slice.
func ReadAll(path string) ([]Entry, error) {
	f, err := os.Open(path)
	if err != nil {
		if os.IsNotExist(err) {
			return nil, nil
		}
		return nil, err
	}
	defer f.Close()

	var entries []Entry
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 0, 64*1024), 4*1024*1024)
	for sc.Scan() {
		raw := strings.TrimSpace(sc.Text())
		if raw == "" {
			continue
		}
		var e Entry
		if err := json.Unmarshal([]byte(raw), &e); err != nil {
			continue // skip corrupt/partial lines gracefully
		}
		entries = append(entries, e)
	}
	if err := sc.Err(); err != nil {
		return entries, err
	}
	return entries, nil
}

// Recall returns all prior moves matching either the exact source SHA-256 or cleaned target path.
func Recall(path, target, sourceSHA string) ([]Entry, error) {
	all, err := ReadAll(path)
	if err != nil {
		return nil, err
	}
	cleanTarget := filepath.Clean(target)
	var out []Entry
	for _, e := range all {
		if (sourceSHA != "" && e.SourceSHA256 == sourceSHA) || (cleanTarget != "." && filepath.Clean(e.Target) == cleanTarget) {
			out = append(out, e)
		}
	}
	return out, nil
}

// Summarize aggregates all entries in the ledger into a compact report.
func Summarize(path string, recentLimit int) (Summary, error) {
	all, err := ReadAll(path)
	if err != nil {
		return Summary{}, err
	}
	sum := Summary{
		LedgerPath: path,
		TotalMoves: len(all),
		ByStatus:   make(map[string]int),
		ByMove:     make(map[string]int),
	}
	files := make(map[string]struct{})
	errCounts := make(map[string]int)
	for _, e := range all {
		if e.Target != "" {
			files[filepath.Clean(e.Target)] = struct{}{}
		}
		sum.ByStatus[string(e.Status)]++
		sum.ByMove[e.Move]++
		if e.ExitCode == 0 && (e.Status == kernel.StatusProved || e.Status == kernel.StatusCertified) {
			sum.VerifiedWins++
		}
		if e.ErrorCode != "" {
			errCounts[e.ErrorCode]++
		}
	}
	sum.UniqueFiles = len(files)
	for code, cnt := range errCounts {
		sum.TopErrors = append(sum.TopErrors, ErrorCount{Code: code, Count: cnt})
	}
	sort.Slice(sum.TopErrors, func(i, j int) bool {
		if sum.TopErrors[i].Count != sum.TopErrors[j].Count {
			return sum.TopErrors[i].Count > sum.TopErrors[j].Count
		}
		return sum.TopErrors[i].Code < sum.TopErrors[j].Code
	})
	if recentLimit > 0 && len(all) > 0 {
		start := len(all) - recentLimit
		if start < 0 {
			start = 0
		}
		sum.Recent = append([]Entry(nil), all[start:]...)
	}
	return sum, nil
}

// FormatSummary renders a human-readable summary of learned moves.
func FormatSummary(s Summary) string {
	var b strings.Builder
	fmt.Fprintf(&b, "Noether Move Ledger (%s)\n", s.LedgerPath)
	fmt.Fprintf(&b, "  total moves:   %d (%d unique targets, %d verified PROVED/CERTIFIED wins)\n",
		s.TotalMoves, s.UniqueFiles, s.VerifiedWins)
	if len(s.ByStatus) > 0 {
		var parts []string
		for _, st := range []kernel.Status{
			kernel.StatusProved,
			kernel.StatusCertified,
			kernel.StatusBounded,
			kernel.StatusChecked,
			kernel.StatusRefuted,
			kernel.StatusUnknown,
		} {
			if n := s.ByStatus[string(st)]; n > 0 {
				parts = append(parts, fmt.Sprintf("%s=%d", st, n))
			}
		}
		if len(parts) > 0 {
			fmt.Fprintf(&b, "  by status:     %s\n", strings.Join(parts, " "))
		}
	}
	if len(s.TopErrors) > 0 {
		var errs []string
		for i, ec := range s.TopErrors {
			if i >= 5 {
				break
			}
			errs = append(errs, fmt.Sprintf("%s(%d)", ec.Code, ec.Count))
		}
		fmt.Fprintf(&b, "  top failures:  %s\n", strings.Join(errs, ", "))
	}
	return b.String()
}
