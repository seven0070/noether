package vade

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
	"time"
)

const (
	defaultPreambleMaxEntries      = 64
	defaultPreambleGrowthThreshold = 16
	defaultPreambleMinSnapshot     = 12
)

type preambleFlight struct {
	done     chan struct{}
	modName  string
	oleanDir string
	err      error
}

type preambleSnapshot struct {
	modName   string
	leanBin   string
	src       string
	lemmaKeys map[string]string
	lastUsed  time.Time
}

// LeanPreambleCache compiles verified LemmaLibrary preambles into standalone
// `.olean` modules keyed by SHA-256(leanBin + preamble) so subsequent Lean checks
// load the preamble instantaneously via `import NoetherPreamble_<hash>` + LEAN_PATH.
//
// To avoid recompiling a monolithic `.olean` every time a batch library grows by
// one lemma, ResolvePreambleContext reuses the largest compatible cached subset
// snapshot (emitting up to GrowthThreshold-1 new lemmas inline) and bounds on-disk
// cache size via LRU eviction (default MaxEntries = 64).
type LeanPreambleCache struct {
	mu              sync.Mutex
	cacheDir        string
	maxEntries      int
	growthThreshold int
	minSnapshot     int
	hits            int
	misses          int
	inflight        map[string]*preambleFlight
	snapshots       []preambleSnapshot
	tmpSeq          uint64
}

// NewLeanPreambleCache creates a preamble cache backed by cacheDir with bounded
// LRU eviction and batch-growth snapshot reuse defaults.
func NewLeanPreambleCache(cacheDir string) *LeanPreambleCache {
	return &LeanPreambleCache{
		cacheDir:        cacheDir,
		maxEntries:      defaultPreambleMaxEntries,
		growthThreshold: defaultPreambleGrowthThreshold,
		minSnapshot:     defaultPreambleMinSnapshot,
		inflight:        make(map[string]*preambleFlight),
	}
}

// SetMaxEntries sets the maximum number of cached `.olean` modules retained in
// cacheDir (values <= 0 disable eviction).
func (c *LeanPreambleCache) SetMaxEntries(max int) {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.maxEntries = max
}

// SetGrowthThreshold configures how many new lemmas beyond the best cached subset
// snapshot must accumulate before ResolvePreambleContext compiles a new snapshot.
func (c *LeanPreambleCache) SetGrowthThreshold(minNewLemmas int) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if minNewLemmas < 1 {
		minNewLemmas = 1
	}
	c.growthThreshold = minNewLemmas
}

// SetMinSnapshotLemmas sets the minimum lemma count required before
// ResolvePreambleContext compiles a reusable snapshot `.olean` (smaller sets are
// emitted inline to avoid `.olean` compile overhead).
func (c *LeanPreambleCache) SetMinSnapshotLemmas(minLemmas int) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if minLemmas < 1 {
		minLemmas = 1
	}
	c.minSnapshot = minLemmas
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
	return c.CompilePreambleContext(context.Background(), leanBin, preamble)
}

// CompilePreambleContext is like CompilePreamble, additionally honoring ctx,
// deduplicating concurrent compiles for the same key via singleflight, writing
// unique temp files with guaranteed cleanup, and enforcing bounded LRU eviction.
func (c *LeanPreambleCache) CompilePreambleContext(ctx context.Context, leanBin, preamble string) (modName, oleanDir string, err error) {
	if strings.TrimSpace(preamble) == "" {
		return "", "", nil
	}
	if leanBin == "" {
		return "", "", errors.New("lean cache: leanBin is empty")
	}

	sum := sha256.Sum256([]byte(leanBin + "\x00" + preamble))
	modName = "NoetherPreamble_" + hex.EncodeToString(sum[:8])

	c.mu.Lock()
	if err := os.MkdirAll(c.cacheDir, 0o755); err != nil {
		c.mu.Unlock()
		return "", "", fmt.Errorf("lean cache mkdir %q: %w", c.cacheDir, err)
	}
	oleanPath := filepath.Join(c.cacheDir, modName+".olean")
	if info, serr := os.Stat(oleanPath); serr == nil && !info.IsDir() && info.Size() > 0 {
		now := time.Now()
		_ = os.Chtimes(oleanPath, now, now)
		c.hits++
		c.mu.Unlock()
		return modName, c.cacheDir, nil
	}
	if c.inflight == nil {
		c.inflight = make(map[string]*preambleFlight)
	}
	if flight, busy := c.inflight[modName]; busy {
		c.mu.Unlock()
		select {
		case <-flight.done:
			if flight.err == nil {
				c.mu.Lock()
				c.hits++
				c.mu.Unlock()
			}
			return flight.modName, flight.oleanDir, flight.err
		case <-ctx.Done():
			return "", "", ctx.Err()
		}
	}
	flight := &preambleFlight{done: make(chan struct{})}
	c.inflight[modName] = flight
	c.misses++
	seq := atomic.AddUint64(&c.tmpSeq, 1)
	c.mu.Unlock()

	srcPath := filepath.Join(c.cacheDir, modName+".lean")
	tmpOlean := fmt.Sprintf("%s.%d.%d.tmp", oleanPath, os.Getpid(), seq)

	finish := func(mod, dir string, ferr error) (string, string, error) {
		c.mu.Lock()
		flight.modName = mod
		flight.oleanDir = dir
		flight.err = ferr
		delete(c.inflight, modName)
		close(flight.done)
		if ferr == nil {
			c.pruneLocked(modName)
		}
		c.mu.Unlock()
		return mod, dir, ferr
	}

	if werr := os.WriteFile(srcPath, []byte(preamble), 0o644); werr != nil {
		return finish("", "", fmt.Errorf("lean cache write %q: %w", srcPath, werr))
	}
	if perr := VerifyLeanPurity(srcPath); perr != nil {
		_ = os.Remove(srcPath)
		return finish("", "", fmt.Errorf("lean cache purity failed: %w", perr))
	}

	if out, cerr := runSubprocessWithTimeout(ctx, defaultLeanCompileTimeout, leanBin, []string{"-R", c.cacheDir, "-o", tmpOlean, srcPath}, nil, nil); cerr != nil {
		_ = os.Remove(tmpOlean)
		_ = os.Remove(srcPath)
		return finish("", "", fmt.Errorf("lean cache compile failed: %w (%s)", cerr, strings.TrimSpace(string(out))))
	}
	if rerr := os.Rename(tmpOlean, oleanPath); rerr != nil {
		_ = os.Remove(tmpOlean)
		_ = os.Remove(srcPath)
		return finish("", "", fmt.Errorf("lean cache rename: %w", rerr))
	}
	return finish(modName, c.cacheDir, nil)
}

func (c *LeanPreambleCache) pruneLocked(keepMod string) {
	if c.maxEntries <= 0 {
		return
	}
	entries, err := os.ReadDir(c.cacheDir)
	if err != nil {
		return
	}
	type oleanEntry struct {
		modName string
		path    string
		modTime time.Time
	}
	var oleans []oleanEntry
	for _, e := range entries {
		name := e.Name()
		if e.IsDir() || !strings.HasPrefix(name, "NoetherPreamble_") || !strings.HasSuffix(name, ".olean") {
			continue
		}
		mod := strings.TrimSuffix(name, ".olean")
		info, ierr := e.Info()
		if ierr != nil {
			continue
		}
		oleans = append(oleans, oleanEntry{
			modName: mod,
			path:    filepath.Join(c.cacheDir, name),
			modTime: info.ModTime(),
		})
	}
	if len(oleans) <= c.maxEntries {
		return
	}
	sort.Slice(oleans, func(i, j int) bool {
		if !oleans[i].modTime.Equal(oleans[j].modTime) {
			return oleans[i].modTime.Before(oleans[j].modTime)
		}
		return oleans[i].modName < oleans[j].modName
	})
	remaining := len(oleans)
	evicted := make(map[string]bool)
	for _, oe := range oleans {
		if remaining <= c.maxEntries {
			break
		}
		if oe.modName == keepMod {
			continue
		}
		if _, busy := c.inflight[oe.modName]; busy {
			continue
		}
		_ = os.Remove(oe.path)
		_ = os.Remove(filepath.Join(c.cacheDir, oe.modName+".lean"))
		evicted[oe.modName] = true
		remaining--
	}
	if len(evicted) > 0 && len(c.snapshots) > 0 {
		kept := c.snapshots[:0]
		for _, snap := range c.snapshots {
			if !evicted[snap.modName] {
				kept = append(kept, snap)
			}
		}
		c.snapshots = kept
	}
}

func (c *LeanPreambleCache) touchSnapshotLocked(modName string) bool {
	oleanPath := filepath.Join(c.cacheDir, modName+".olean")
	info, err := os.Stat(oleanPath)
	if err != nil || info.IsDir() || info.Size() == 0 {
		return false
	}
	now := time.Now()
	if err := os.Chtimes(oleanPath, now, now); err != nil {
		return false
	}
	for i := range c.snapshots {
		if c.snapshots[i].modName == modName {
			c.snapshots[i].lastUsed = now
			break
		}
	}
	return true
}

func (c *LeanPreambleCache) dropSnapshotLocked(modName string) {
	kept := c.snapshots[:0]
	for _, snap := range c.snapshots {
		if snap.modName != modName {
			kept = append(kept, snap)
		}
	}
	c.snapshots = kept
}

func lemmaContentHash(l VerifiedLemma) string {
	sum := sha256.Sum256([]byte(l.Name + "\x00" + l.Statement + "\x00" + l.ProofBody))
	return hex.EncodeToString(sum[:8])
}

func renderLemmasOnly(lemmas []VerifiedLemma) string {
	var sb strings.Builder
	for _, l := range lemmas {
		sb.WriteString(renderLeanTheorem(l.Name, l.Statement, l.ProofBody))
		sb.WriteByte('\n')
	}
	return sb.String()
}

func missingCoreDefs(baseSrc, extraSrc string) string {
	if strings.TrimSpace(extraSrc) == "" {
		return ""
	}
	combined := extraSrc
	needed := make([]bool, len(noetherCoreLeanDefs))
	changed := true
	for changed {
		changed = false
		for i, d := range noetherCoreLeanDefs {
			if needed[i] || strings.Contains(baseSrc, d.Header) {
				continue
			}
			if strings.Contains(combined, d.Symbol) {
				needed[i] = true
				combined += "\n" + d.Source
				changed = true
			}
		}
	}
	var sb strings.Builder
	for i, d := range noetherCoreLeanDefs {
		if needed[i] {
			sb.WriteString(d.Source)
			sb.WriteByte('\n')
		}
	}
	return sb.String()
}

// ResolvePreambleContext returns either a cached `.olean` module plus any delta
// inline declarations (`modName != ""`), or a pure inline preamble (`modName == ""`)
// for the given prior lemmas and target statement.
//
// Soundness invariants:
//   - A cached snapshot is reused ONLY when every (name, content-hash) pair in
//     the snapshot matches an entry in prior identically (strict subset).
//   - Missing core definitions are computed relative to the snapshot source so
//     neither duplicates nor missing symbols can occur.
//   - exactFull is true only when modName covers all of prior AND inlinePrefix is empty.
func (c *LeanPreambleCache) ResolvePreambleContext(ctx context.Context, leanBin string, prior []VerifiedLemma, extraStmt string) (modName, oleanDir, inlinePrefix string, exactFull bool, err error) {
	if len(prior) == 0 {
		return "", "", EnsureCoreDefsFor("", extraStmt), true, nil
	}
	if leanBin == "" {
		return "", "", EnsureCoreDefsFor(PreambleFor(prior), extraStmt), false, errors.New("lean cache: leanBin is empty")
	}

	wantHashes := make(map[string]string, len(prior))
	for _, l := range prior {
		wantHashes[l.Name] = lemmaContentHash(l)
	}

	c.mu.Lock()
	minSnap := c.minSnapshot
	if minSnap < 1 {
		minSnap = defaultPreambleMinSnapshot
	}
	growth := c.growthThreshold
	if growth < 1 {
		growth = defaultPreambleGrowthThreshold
	}
	bestIdx := -1
	bestCovered := -1
	alive := c.snapshots[:0]
	for _, snap := range c.snapshots {
		oleanPath := filepath.Join(c.cacheDir, snap.modName+".olean")
		if info, serr := os.Stat(oleanPath); serr != nil || info.IsDir() || info.Size() == 0 {
			continue
		}
		alive = append(alive, snap)
		if snap.leanBin != leanBin {
			continue
		}
		subset := true
		for name, h := range snap.lemmaKeys {
			if wantHashes[name] != h {
				subset = false
				break
			}
		}
		if subset && len(snap.lemmaKeys) > bestCovered {
			bestIdx = len(alive) - 1
			bestCovered = len(snap.lemmaKeys)
		}
	}
	c.snapshots = alive
	var best preambleSnapshot
	hasBest := bestIdx >= 0
	if hasBest {
		best = c.snapshots[bestIdx]
	}

	var missing []VerifiedLemma
	if hasBest {
		for _, l := range prior {
			if _, ok := best.lemmaKeys[l.Name]; !ok {
				missing = append(missing, l)
			}
		}
	} else {
		missing = prior
	}

	if hasBest && len(missing) == 0 {
		if c.touchSnapshotLocked(best.modName) {
			c.hits++
			c.mu.Unlock()
			inlineCore := missingCoreDefs(best.src, extraStmt)
			return best.modName, c.cacheDir, inlineCore, inlineCore == "", nil
		}
		c.dropSnapshotLocked(best.modName)
		hasBest = false
		missing = prior
	}

	if len(prior) < minSnap {
		c.mu.Unlock()
		return "", "", EnsureCoreDefsFor(PreambleFor(prior), extraStmt), false, nil
	}

	if hasBest && len(missing) < growth {
		if c.touchSnapshotLocked(best.modName) {
			c.hits++
			c.mu.Unlock()
			deltaSrc := renderLemmasOnly(missing)
			inlineCore := missingCoreDefs(best.src, deltaSrc+"\n"+extraStmt)
			return best.modName, c.cacheDir, inlineCore + deltaSrc, false, nil
		}
		c.dropSnapshotLocked(best.modName)
	}
	c.mu.Unlock()

	snapSrc := EnsureCoreDefs(PreambleFor(prior))
	mod, dir, cerr := c.CompilePreambleContext(ctx, leanBin, snapSrc)
	if cerr != nil {
		return "", "", EnsureCoreDefsFor(PreambleFor(prior), extraStmt), false, cerr
	}
	c.mu.Lock()
	found := false
	for i := range c.snapshots {
		if c.snapshots[i].modName == mod && c.snapshots[i].leanBin == leanBin {
			c.snapshots[i].lastUsed = time.Now()
			found = true
			break
		}
	}
	if !found {
		c.snapshots = append(c.snapshots, preambleSnapshot{
			modName:   mod,
			leanBin:   leanBin,
			src:       snapSrc,
			lemmaKeys: wantHashes,
			lastUsed:  time.Now(),
		})
		if c.maxEntries > 0 && len(c.snapshots) > c.maxEntries {
			sort.Slice(c.snapshots, func(i, j int) bool {
				return c.snapshots[i].lastUsed.Before(c.snapshots[j].lastUsed)
			})
			c.snapshots = c.snapshots[len(c.snapshots)-c.maxEntries:]
		}
	}
	c.mu.Unlock()

	inlineCore := missingCoreDefs(snapSrc, extraStmt)
	return mod, dir, inlineCore, inlineCore == "", nil
}

// RunLeanCheckWithLeanPath runs the exact same purity, Lean 4 kernel, and
// `#print axioms` audit as RunLeanCheck, additionally prepending leanPathDir to
// LEAN_PATH so cached `.olean` preambles can be imported.
func RunLeanCheckWithLeanPath(leanBin, leanPath, axiomSymbol, leanPathDir string) (string, error) {
	return RunLeanCheckWithLeanPathContext(context.Background(), leanBin, leanPath, axiomSymbol, leanPathDir)
}

// RunLeanCheckWithLeanPathContext is like RunLeanCheckWithLeanPath, additionally
// honoring ctx and enforcing a hard per-call Lean timeout with process-group cleanup.
func RunLeanCheckWithLeanPathContext(ctx context.Context, leanBin, leanPath, axiomSymbol, leanPathDir string) (string, error) {
	if leanPathDir == "" {
		return RunLeanCheckContext(ctx, leanBin, leanPath, axiomSymbol)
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
	env := append([]string{}, os.Environ()...)
	if prev := os.Getenv("LEAN_PATH"); prev != "" {
		env = append(env, "LEAN_PATH="+leanPathDir+string(os.PathListSeparator)+prev)
	} else {
		env = append(env, "LEAN_PATH="+leanPathDir)
	}
	outBytes, runErr := runSubprocessWithTimeout(ctx, defaultLeanCheckTimeout, leanBin, []string{"--stdin"}, &input, env)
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
