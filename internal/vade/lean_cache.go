package vade

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
)

// LeanPreambleCache compiles verified LemmaLibrary preambles once into standalone
// `.olean` modules keyed by SHA-256(leanBin + preamble) so subsequent Lean checks
// load the preamble instantaneously via `import NoetherPreamble_<hash>` + LEAN_PATH.
type LeanPreambleCache struct {
	mu       sync.Mutex
	cacheDir string
	hits     int
	misses   int
}

// NewLeanPreambleCache creates a preamble cache backed by cacheDir.
func NewLeanPreambleCache(cacheDir string) *LeanPreambleCache {
	return &LeanPreambleCache{cacheDir: cacheDir}
}

// Stats returns cache hit and miss counts.
func (c *LeanPreambleCache) Stats() (hits, misses int) {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.hits, c.misses
}

// CompilePreamble returns a cached or freshly compiled Lean 4 module name and
// LEAN_PATH directory for preamble. Callers should fall back to inline preamble
// if an error is returned.
func (c *LeanPreambleCache) CompilePreamble(leanBin, preamble string) (modName, oleanDir string, err error) {
	if strings.TrimSpace(preamble) == "" {
		return "", "", nil
	}
	if leanBin == "" {
		return "", "", errors.New("lean cache: leanBin is empty")
	}

	sum := sha256.Sum256([]byte(leanBin + "\x00" + preamble))
	modName = "NoetherPreamble_" + hex.EncodeToString(sum[:8])

	c.mu.Lock()
	defer c.mu.Unlock()

	if err := os.MkdirAll(c.cacheDir, 0o755); err != nil {
		return "", "", fmt.Errorf("lean cache mkdir %q: %w", c.cacheDir, err)
	}
	oleanPath := filepath.Join(c.cacheDir, modName+".olean")
	if info, serr := os.Stat(oleanPath); serr == nil && !info.IsDir() && info.Size() > 0 {
		c.hits++
		return modName, c.cacheDir, nil
	}

	c.misses++
	srcPath := filepath.Join(c.cacheDir, modName+".lean")
	if werr := os.WriteFile(srcPath, []byte(preamble), 0o644); werr != nil {
		return "", "", fmt.Errorf("lean cache write %q: %w", srcPath, werr)
	}
	if perr := VerifyLeanPurity(srcPath); perr != nil {
		_ = os.Remove(srcPath)
		return "", "", fmt.Errorf("lean cache purity failed: %w", perr)
	}

	tmpOlean := oleanPath + ".tmp"
	cmd := exec.Command(leanBin, "-R", c.cacheDir, "-o", tmpOlean, srcPath)
	if out, cerr := cmd.CombinedOutput(); cerr != nil {
		_ = os.Remove(tmpOlean)
		return "", "", fmt.Errorf("lean cache compile failed: %w (%s)", cerr, strings.TrimSpace(string(out)))
	}
	if rerr := os.Rename(tmpOlean, oleanPath); rerr != nil {
		_ = os.Remove(tmpOlean)
		return "", "", fmt.Errorf("lean cache rename: %w", rerr)
	}
	return modName, c.cacheDir, nil
}

// RunLeanCheckWithLeanPath runs the exact same purity, Lean 4 kernel, and
// `#print axioms` audit as RunLeanCheck, additionally prepending leanPathDir to
// LEAN_PATH so cached `.olean` preambles can be imported.
func RunLeanCheckWithLeanPath(leanBin, leanPath, axiomSymbol, leanPathDir string) (string, error) {
	if leanPathDir == "" {
		return RunLeanCheck(leanBin, leanPath, axiomSymbol)
	}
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
	cmd := exec.Command(leanBin, "--stdin")
	cmd.Stdin = &input
	env := append([]string{}, os.Environ()...)
	if prev := os.Getenv("LEAN_PATH"); prev != "" {
		env = append(env, "LEAN_PATH="+leanPathDir+string(os.PathListSeparator)+prev)
	} else {
		env = append(env, "LEAN_PATH="+leanPathDir)
	}
	cmd.Env = env
	outBytes, runErr := cmd.CombinedOutput()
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

var defaultLeanPreambleCache = NewLeanPreambleCache(filepath.Join(os.TempDir(), "noether-lean-preamble-cache"))
