// Package repair implements the Level 8 Multi-Class, Multi-Round Self-Aware Sandbox
// Auto-Repair engine.
//
// Every candidate patch is synthesized from structured diagnostics, written to a
// disposable sandbox directory, and verified by the real toolchain (bin/noether
// check + run when available) together with the Level 7 cell mesh. The original
// file is never touched unless Options.Apply is set AND the final patched source
// passes an independent re-verification AND the hard soundness guard (no theorem /
// assert / contract clause was edited).
//
// The package is outside the trusted computing base: a repair is only ever
// reported as successful if the unchanged verifier says so.
package repair

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"time"

	"noether/internal/kernel"
	"noether/internal/sandbox"
)

// Verdict values reported in Result.Verdict.
const (
	VerdictClean        = "CLEAN"        // nothing to repair
	VerdictRepaired     = "REPAIRED"     // all errors cleared, verified, guard intact
	VerdictUnrepairable = "UNREPAIRABLE" // errors remain; the file stays REFUTED
)

// DefaultMaxRounds bounds the iterative repair loop.
const DefaultMaxRounds = 4

// Options configures an Attempt.
type Options struct {
	MaxRounds  int           // default 4: at most one verified fix per round
	Apply      bool          // write the verified patch to the original file
	NoetherBin string        // path to bin/noether; auto-located when empty
	Timeout    time.Duration // per sandbox verification command (default 30s)
	Verifier   Verifier      // override (tests only); default: bin/noether inside the sealed bwrap sandbox
	// SandboxMode forces the sandbox isolation mode (tests). Any mode other than the bwrap
	// minimal-rootfs modes makes repair fail closed with *SealError.
	SandboxMode sandbox.IsolationMode
}

// Patch is one verified, accepted edit.
type Patch struct {
	Round    int    `json:"round"`
	Class    string `json:"class"`
	Strategy string `json:"strategy"`
	Fixes    string `json:"fixes"`
	Line     int    `json:"line"`
	OldLine  string `json:"old_line"`
	NewLine  string `json:"new_line"`
}

// Round records one iteration of the repair loop.
type Round struct {
	N            int      `json:"n"`
	ErrorsBefore int      `json:"errors_before"`
	ErrorsAfter  int      `json:"errors_after"`
	Tried        int      `json:"candidates_tried"`
	RolledBack   []string `json:"rolled_back,omitempty"`
	Accepted     *Patch   `json:"accepted,omitempty"`
	Note         string   `json:"note,omitempty"`
}

// Result captures an isolated sandbox repair attempt and its verified outcome.
type Result struct {
	File          string        `json:"file"`
	BeforeStatus  kernel.Status `json:"before_status"`
	AfterStatus   kernel.Status `json:"after_status"`
	BeforeRefuted int           `json:"before_refuted"`
	AfterRefuted  int           `json:"after_refuted"`
	Repaired      bool          `json:"repaired"`
	// Strategy joins the strategies of all accepted patches; Line/OldLine/NewLine describe the first patch.
	Strategy      string   `json:"strategy,omitempty"`
	Line          int      `json:"line,omitempty"`
	OldLine       string   `json:"old_line,omitempty"`
	NewLine       string   `json:"new_line,omitempty"`
	PatchedSource string   `json:"patched_source,omitempty"` // only set when Repaired
	Diagnostics   []string `json:"diagnostics,omitempty"`    // original errors

	Verdict   string   `json:"verdict"`
	Engine    string   `json:"engine,omitempty"`
	Patches   []Patch  `json:"patches,omitempty"`
	Rounds    []Round  `json:"rounds,omitempty"`
	Refusals  []string `json:"refusals,omitempty"`  // diagnostics deliberately NOT repaired, with reason
	Remaining []string `json:"remaining,omitempty"` // errors still present when the loop stopped
	// Refusal classifies a deliberate refusal that is not an ordinary "no verified patch":
	// "escape" (host-escape attempt, REFUTED) or "not-source" (a certificate/evidence artifact).
	Refusal string   `json:"refusal,omitempty"`
	Escape  []string `json:"escape_attempts,omitempty"`
	// Sealed is true when every program execution of this attempt ran inside the bwrap
	// minimal-rootfs sandbox; SandboxMode names the exact isolation mode.
	Sealed      bool   `json:"sealed"`
	SandboxMode string `json:"sandbox_mode,omitempty"`
	Applied     bool   `json:"applied"`
	GuardOK     bool   `json:"soundness_guard_ok"` // protected theorem/assert/clause text is byte-for-byte (whitespace-normalized) unchanged
}

// Attempt runs the repair engine with default options (dry run: never writes the file).
func Attempt(file string) (Result, error) { return AttemptWith(file, Options{}) }

func sha(s string) string {
	h := sha256.Sum256([]byte(s))
	return hex.EncodeToString(h[:])
}

// copySiblings copies exactly the imported sibling .noe files (the screened import closure) so
// relative imports resolve inside the sandbox; unrelated files in the directory are NOT copied.
func copySiblings(srcFile, dstDir string, names []string) {
	n, total := 0, int64(0)
	for _, name := range names {
		src := filepath.Join(filepath.Dir(srcFile), name)
		info, err := os.Lstat(src)
		if err != nil || !info.Mode().IsRegular() || info.Size() > 1<<20 || total+info.Size() > 4<<20 || n >= 64 {
			continue
		}
		b, err := os.ReadFile(src)
		if err != nil {
			continue
		}
		if os.WriteFile(filepath.Join(dstDir, name), b, 0o600) == nil {
			n++
			total += info.Size()
		}
	}
}

// isCertArtifact reports whether the file is a certificate/evidence JSON, not source.
func isCertArtifact(file, src string) bool {
	if strings.EqualFold(filepath.Ext(file), ".json") {
		return true
	}
	t := strings.TrimSpace(src)
	return strings.HasPrefix(t, "{") && strings.Contains(t, "\"schema\"") && strings.Contains(t, "cert/")
}

// escapeResult builds the refusal for a program that tries to escape the sandbox. It is
// UNREPAIRABLE and REFUTED: repair never deletes the offending call or rewrites the path.
func escapeResult(file string, findings []EscapeFinding) Result {
	var msgs []string
	for _, f := range findings {
		msgs = append(msgs, f.String())
	}
	return escapeResultMsgs(file, msgs)
}

func escapeDiags(o Outcome) []string {
	var out []string
	for _, d := range o.Diags {
		if d.Code == EscapeCode {
			out = append(out, d.String())
		}
	}
	return out
}

func escapeResultMsgs(file string, msgs []string) Result {
	return Result{
		File: file, BeforeStatus: kernel.StatusRefuted, AfterStatus: kernel.StatusRefuted,
		BeforeRefuted: len(msgs), AfterRefuted: len(msgs),
		Verdict: VerdictUnrepairable, GuardOK: true, Refusal: "escape",
		Diagnostics: msgs, Escape: msgs,
		Refusals: []string{"REFUSED — sandbox escape attempt: the program tries to reach the host (filesystem write / import outside its directory). " +
			"It is REFUTED and UNREPAIRABLE: repair never deletes the offending call or rewrites its path, and nothing was executed."},
	}
}

type attemptState struct {
	ver      Verifier
	dir      string
	file     string // sandbox file
	cache    map[string]Outcome
	baseName string
}

func (s *attemptState) verify(src string) (Outcome, error) {
	key := sha(src)
	if o, ok := s.cache[key]; ok {
		return o, nil
	}
	if fs := ScreenEscape(filepath.Base(s.file), src); len(fs) > 0 {
		// A candidate (or the original) that reaches for the host is never executed.
		o := Outcome{Engine: "escape screen", Status: kernel.StatusRefuted}
		for _, f := range fs {
			o.Diags = append(o.Diags, Diag{Code: EscapeCode, Message: f.Message, Line: f.Line, Col: 1, Stage: 2})
		}
		s.cache[key] = o
		return o, nil
	}
	if err := os.WriteFile(s.file, []byte(src), 0o600); err != nil {
		return Outcome{}, err
	}
	o, err := s.ver.Verify(s.file)
	if err != nil {
		return o, err
	}
	s.cache[key] = o
	return o, nil
}

// acceptCandidate implements the roll-back rule: the targeted diagnostic must
// disappear (or occur less often), and no error may be introduced. Errors of a LATER
// pipeline stage than anything seen before are not "introduced": they were merely
// masked (e.g. type errors hidden behind a syntax error) and are fixed in later rounds.
func acceptCandidate(before, after Outcome, target Diag) (bool, string) {
	tk := target.key()
	if after.count(tk) >= before.count(tk) {
		return false, fmt.Sprintf("target error still present: %s", target.Code)
	}
	ms := before.maxStage()
	seen := map[string]bool{}
	for _, d := range after.Diags {
		k := d.key()
		if seen[k] {
			continue
		}
		seen[k] = true
		if after.count(k) > before.count(k) && d.Stage <= ms {
			return false, fmt.Sprintf("introduced new error %s: %s", d.Code, d.Message)
		}
	}
	return true, ""
}

// AttemptWith runs the Multi-Class, Multi-Round sandbox repair loop.
func AttemptWith(file string, opts Options) (Result, error) {
	srcBytes, err := os.ReadFile(file)
	if err != nil {
		return Result{}, err
	}
	orig := string(srcBytes)
	if opts.MaxRounds <= 0 {
		opts.MaxRounds = DefaultMaxRounds
	}
	if opts.Timeout <= 0 {
		opts.Timeout = 30 * time.Second
	}
	// ---- static refusals: nothing is executed or host-loaded for these ----
	if isCertArtifact(file, orig) {
		return Result{File: file, BeforeStatus: kernel.StatusUnknown, AfterStatus: kernel.StatusUnknown, Verdict: VerdictUnrepairable, GuardOK: true,
			Refusal: "not-source",
			Refusals: []string{"REFUSED — " + filepath.Base(file) + " is a certificate/evidence artifact, not Noether source: repair only edits .noe programs. " +
				"Certificates are never edited or regenerated by repair; check them with bin/noether-verify (a tampered or forged certificate stays REFUTED)."}}, nil
	}
	siblings, findings := importClosure(file, orig)
	if len(findings) > 0 {
		return escapeResult(file, findings), nil
	}

	// ---- seal: candidates run ONLY in the bwrap minimal-rootfs sandbox, or not at all ----
	mode := opts.SandboxMode
	if mode == "" {
		mode = sandbox.DetectIsolationMode()
	}
	ver := opts.Verifier
	if ver == nil {
		if !mode.IsBwrapFS() {
			return Result{}, &SealError{Mode: mode}
		}
		bin := locateNoether(opts.NoetherBin, file)
		if bin == "" {
			return Result{}, &SealError{Mode: mode, Detail: "cannot locate bin/noether to execute inside the sealed sandbox"}
		}
		ver = sealedVerifier{bin: bin, timeout: opts.Timeout, forceMode: opts.SandboxMode}
	}

	tmpDir, err := os.MkdirTemp("", "noether-repair-*")
	if err != nil {
		return Result{}, err
	}
	defer os.RemoveAll(tmpDir)
	copySiblings(file, tmpDir, siblings)
	st := &attemptState{ver: ver, dir: tmpDir, file: filepath.Join(tmpDir, filepath.Base(file)), cache: map[string]Outcome{}}

	before, err := st.verify(orig)
	if err != nil {
		return Result{}, err
	}
	if esc := escapeDiags(before); len(esc) > 0 {
		return escapeResultMsgs(file, esc), nil
	}
	_, isSealed := ver.(sealedVerifier)
	res := Result{
		Sealed:        isSealed,
		SandboxMode:   string(mode),
		File:          file,
		BeforeStatus:  before.Status,
		AfterStatus:   before.Status,
		BeforeRefuted: before.RefutedCells,
		AfterRefuted:  before.RefutedCells,
		Engine:        before.Engine,
		GuardOK:       true,
		Verdict:       VerdictClean,
	}
	if len(before.Diags) == 0 {
		return res, nil
	}
	for _, d := range before.Diags {
		res.Diagnostics = append(res.Diagnostics, d.String())
	}
	res.Verdict = VerdictUnrepairable

	origFrags := protectedFragments(strings.Split(orig, "\n"))
	cur, curOut := orig, before
	refusals := map[string]bool{}
	var patches []Patch

	for round := 1; round <= opts.MaxRounds && len(curOut.Diags) > 0; round++ {
		rd := Round{N: round, ErrorsBefore: len(curOut.Diags), ErrorsAfter: len(curOut.Diags)}
		lines := strings.Split(cur, "\n")
		prot := protectedLines(lines)
		ctx := buildCtx(st.file, cur)

		minStage := curOut.Diags[0].Stage
		var targets []Diag
		for _, d := range curOut.Diags {
			if d.Stage == minStage {
				targets = append(targets, d)
			}
		}

		progressed := false
		for _, tgt := range targets {
			if prot[tgt.Line] {
				refusals[fmt.Sprintf("L%d [%s]: REFUSED — inside a protected theorem/assert/contract region; repair never edits or weakens a specification (%s)", tgt.Line, tgt.Code, tgt.Message)] = true
				continue
			}
			cands, why := genCandidates(lines, tgt, ctx)
			if len(cands) == 0 {
				refusals[fmt.Sprintf("L%d [%s]: %s", tgt.Line, tgt.Code, why)] = true
				continue
			}
			type ok struct {
				c   cand
				out Outcome
			}
			var accepted []ok
			for _, c := range cands {
				if c.src == cur {
					continue
				}
				rd.Tried++
				if !equalStrings(protectedFragments(strings.Split(c.src, "\n")), origFrags) {
					rd.RolledBack = append(rd.RolledBack, c.strategy+": would modify a protected theorem/assert/contract line")
					continue
				}
				out, err := st.verify(c.src)
				if err != nil {
					return res, err
				}
				if len(escapeDiags(out)) > 0 {
					rd.RolledBack = append(rd.RolledBack, c.strategy+": candidate reaches for the host (sandbox escape) — never accepted")
					continue
				}
				if good, reason := acceptCandidate(curOut, out, tgt); !good {
					rd.RolledBack = append(rd.RolledBack, c.strategy+": "+reason)
					continue
				}
				accepted = append(accepted, ok{c, out})
			}
			if len(accepted) == 0 {
				refusals[fmt.Sprintf("L%d [%s]: every candidate was rolled back (%d tried)", tgt.Line, tgt.Code, len(cands))] = true
				continue
			}
			sort.SliceStable(accepted, func(i, j int) bool {
				a, b := accepted[i], accepted[j]
				if len(a.out.Diags) != len(b.out.Diags) {
					return len(a.out.Diags) < len(b.out.Diags)
				}
				if a.c.score != b.c.score {
					return a.c.score > b.c.score
				}
				return a.c.dist < b.c.dist
			})
			best := accepted[0]
			if len(accepted) > 1 {
				o := accepted[1]
				if len(o.out.Diags) == len(best.out.Diags) && o.c.score == best.c.score && o.c.dist == best.c.dist && o.c.src != best.c.src {
					refusals[fmt.Sprintf("L%d [%s]: AMBIGUOUS — %q and %q both verify equally well; refusing to guess", tgt.Line, tgt.Code, best.c.strategy, o.c.strategy)] = true
					continue
				}
			}
			p := Patch{Round: round, Class: best.c.class, Strategy: best.c.strategy, Fixes: tgt.String(), Line: best.c.line, OldLine: best.c.oldLine, NewLine: best.c.newLine}
			patches = append(patches, p)
			rd.Accepted = &p
			cur, curOut = best.c.src, best.out
			rd.ErrorsAfter = len(curOut.Diags)
			progressed = true
			break
		}
		res.Rounds = append(res.Rounds, rd)
		if !progressed {
			res.Rounds[len(res.Rounds)-1].Note = "no verified candidate for any remaining error; stopping"
			break
		}
	}
	if len(curOut.Diags) > 0 && len(res.Rounds) > 0 && res.Rounds[len(res.Rounds)-1].Note == "" && len(res.Rounds) >= opts.MaxRounds {
		res.Rounds[len(res.Rounds)-1].Note = fmt.Sprintf("round limit (%d) reached with errors remaining", opts.MaxRounds)
	}

	for r := range refusals {
		res.Refusals = append(res.Refusals, r)
	}
	sort.Strings(res.Refusals)

	// Final independent re-verification of the complete patched source in a FRESH sandbox.
	finalClean := false
	if len(curOut.Diags) == 0 && cur != orig {
		fdir, err := os.MkdirTemp("", "noether-repair-final-*")
		if err == nil {
			defer os.RemoveAll(fdir)
			copySiblings(file, fdir, siblings)
			fs := &attemptState{ver: ver, dir: fdir, file: filepath.Join(fdir, filepath.Base(file)), cache: map[string]Outcome{}}
			fo, err := fs.verify(cur)
			if err == nil && len(fo.Diags) == 0 {
				finalClean = true
				curOut = fo
			} else if err == nil {
				curOut = fo
			}
		}
	}
	guardOK := equalStrings(protectedFragments(strings.Split(cur, "\n")), origFrags)
	res.GuardOK = guardOK

	if finalClean && guardOK {
		res.Verdict = VerdictRepaired
		res.Repaired = true
		res.AfterStatus = curOut.Status
		res.AfterRefuted = curOut.RefutedCells
		res.PatchedSource = cur
		res.Patches = patches
		var strategies []string
		for _, p := range patches {
			strategies = append(strategies, fmt.Sprintf("r%d:%s", p.Round, p.Strategy))
		}
		res.Strategy = strings.Join(strategies, "; ")
		res.Line, res.OldLine, res.NewLine = patches[0].Line, patches[0].OldLine, patches[0].NewLine
		if opts.Apply {
			if err := applyPatch(file, orig, cur); err != nil {
				res.Refusals = append(res.Refusals, "apply refused: "+err.Error())
				res.Repaired, res.Verdict = false, VerdictUnrepairable
				res.PatchedSource = ""
				res.AfterStatus, res.AfterRefuted = kernel.StatusRefuted, len(before.Diags)
				return res, nil
			}
			res.Applied = true
		}
		return res, nil
	}

	// Not repaired: report honestly. The file stays REFUTED and nothing is written.
	res.AfterStatus = kernel.StatusRefuted
	res.AfterRefuted = max(len(curOut.Diags), 1)
	for _, d := range curOut.Diags {
		res.Remaining = append(res.Remaining, d.String())
	}
	if len(curOut.Diags) == 0 {
		res.Remaining = append(res.Remaining, "final re-verification or soundness guard failed")
	}
	return res, nil
}

// applyPatch atomically replaces file with patched, but only if file still holds
// the exact bytes that were repaired (no concurrent modification).
func applyPatch(file, orig, patched string) error {
	now, err := os.ReadFile(file)
	if err != nil {
		return err
	}
	if string(now) != orig {
		return fmt.Errorf("%s changed since the repair started", file)
	}
	info, err := os.Stat(file)
	if err != nil {
		return err
	}
	tmp, err := os.CreateTemp(filepath.Dir(file), ".noether-repair-*")
	if err != nil {
		return err
	}
	tmpName := tmp.Name()
	if _, err := tmp.WriteString(patched); err != nil {
		tmp.Close()
		os.Remove(tmpName)
		return err
	}
	if err := tmp.Close(); err != nil {
		os.Remove(tmpName)
		return err
	}
	if err := os.Chmod(tmpName, info.Mode().Perm()); err != nil {
		os.Remove(tmpName)
		return err
	}
	if err := os.Rename(tmpName, file); err != nil {
		os.Remove(tmpName)
		return err
	}
	return nil
}
