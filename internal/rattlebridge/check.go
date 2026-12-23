package rattlebridge

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strings"
	"time"

	"noether/internal/kernel"
)

// DefaultSearchDirs lists the external read-only directories inspected for a built Rattle installation.
// Note: AnTT (/workspace/noether/external/rattle/antt/target/release/antt) checks .antt files,
// not Rattle .rt source, and is intentionally never returned by FindRattleBinary.
var DefaultSearchDirs = []string{
	"/workspace/noether/external/rattle/rattle/target/release",
	"/workspace/noether/external/rattle/target/release",
	"/workspace/noether/tools/bin",
}

// CheckTimeout bounds each external Rattle step invocation.
var CheckTimeout = 60 * time.Second

// RattleEnv holds the executable and required proof-checking inputs for a Rattle installation.
// Per Rattle's CLI (compiler/cli/rattle/src/proofs.rt, compiler/cli/src/arguments.rt, and
// bazel/proofs.bzl):
//   - contracts and theorem require --logic-hashes FILE and matching stdlib --interface (.rti) and --contracts files;
//   - verdict links theorems in dependency-first order (stdlib .theorem files first, then the program's .theorem);
//   - --library-crates NAME,... identifies the standard library crates to the prover.
type RattleEnv struct {
	Binary        string
	LogicHashes   string
	LogicLibs     []string // optional NAME=FOLDER entries for --logic
	CheckedLogic  string   // optional folder for --checked-logic
	StdInterfaces []string // .rti files passed via --interface
	StdContracts  []string // .contracts files passed via --contracts
	StdTheorems   []string // stdlib .theorem files passed to verdict (dependencies first)
	LibraryCrates []string // crate names passed via --library-crates NAME,...
}

// MissingPrerequisites returns human-readable descriptions of any required Rattle inputs
// that are not available in env.
func (e RattleEnv) MissingPrerequisites() []string {
	var missing []string
	if e.Binary == "" {
		missing = append(missing, "rattle executable")
	}
	if e.LogicHashes == "" {
		missing = append(missing, "--logic-hashes file")
	}
	if len(e.StdInterfaces) == 0 {
		missing = append(missing, "stdlib --interface (.rti) files")
	}
	if len(e.StdContracts) == 0 {
		missing = append(missing, "stdlib --contracts (.contracts) files")
	} else if len(e.StdContracts) < len(e.StdInterfaces) {
		missing = append(missing, fmt.Sprintf("matching stdlib --contracts for each --interface (have %d contracts for %d interfaces)", len(e.StdContracts), len(e.StdInterfaces)))
	}
	if len(e.StdTheorems) == 0 {
		missing = append(missing, "stdlib .theorem files for verdict")
	}
	return missing
}

// stdlibCrateRank orders Rattle's standard library crates dependencies-first
// (matching library/*/BUILD.bazel in Rattle).
var stdlibCrateRank = map[string]int{
	"core":   10,
	"os":     20, // library/access depends on library/os
	"access": 30,
	"bump":   40,
	"arena":  50,
	"heap":   60,
	"global": 70,
	"alloc":  80,
	"std":    90,
}

func crateStem(path string) string {
	base := filepath.Base(path)
	if idx := strings.IndexByte(base, '.'); idx >= 0 {
		return base[:idx]
	}
	return base
}

func sortDepsFirst(paths []string) {
	sort.SliceStable(paths, func(i, j int) bool {
		si, sj := crateStem(paths[i]), crateStem(paths[j])
		ri, oki := stdlibCrateRank[si]
		rj, okj := stdlibCrateRank[sj]
		if oki && okj && ri != rj {
			return ri < rj
		}
		if oki != okj {
			return oki
		}
		return paths[i] < paths[j]
	})
}

// FindRattleBinary looks for an executable "rattle" binary in searchDirs (or DefaultSearchDirs).
// It never modifies any external directory and never treats "antt" as a Rattle .rt checker.
// Returns "" if no Rattle binary is available.
func FindRattleBinary(searchDirs ...string) string {
	dirs := searchDirs
	if len(dirs) == 0 {
		dirs = DefaultSearchDirs
	}
	for _, d := range dirs {
		cand := filepath.Join(d, "rattle")
		info, err := os.Stat(cand)
		if err == nil && !info.IsDir() && info.Mode()&0o111 != 0 {
			return cand
		}
	}
	return ""
}

func isRegularFile(p string) bool {
	info, err := os.Stat(p)
	return err == nil && !info.IsDir()
}

func isDir(p string) bool {
	info, err := os.Stat(p)
	return err == nil && info.IsDir()
}

// DiscoverRattleEnv inspects searchDirs (or DefaultSearchDirs) for a built Rattle binary
// and its required proof-checking artifacts (--logic-hashes, stdlib .rti interfaces,
// stdlib .contracts files, stdlib .theorem files, and --library-crates names).
// Never modifies external directories.
func DiscoverRattleEnv(searchDirs ...string) RattleEnv {
	var env RattleEnv
	env.Binary = FindRattleBinary(searchDirs...)
	if env.Binary == "" {
		return env
	}
	baseDir := filepath.Dir(env.Binary)
	probeDirs := []string{baseDir, filepath.Join(baseDir, "stdlib"), filepath.Join(baseDir, "share", "rattle")}

	// 1. --logic-hashes FILE
	if p := os.Getenv("RATTLE_LOGIC_HASHES"); p != "" && isRegularFile(p) {
		env.LogicHashes = p
	} else {
		for _, d := range probeDirs {
			for _, nm := range []string{"logic-hashes", "logic.hashes", "logic_hashes.txt"} {
				cand := filepath.Join(d, nm)
				if isRegularFile(cand) {
					env.LogicHashes = cand
					break
				}
			}
			if env.LogicHashes != "" {
				break
			}
		}
	}

	// 2. Optional --checked-logic FOLDER
	if p := os.Getenv("RATTLE_CHECKED_LOGIC"); p != "" && isDir(p) {
		env.CheckedLogic = p
	} else {
		for _, d := range probeDirs {
			cand := filepath.Join(d, "checked-logic")
			if isDir(cand) {
				env.CheckedLogic = cand
				break
			}
		}
	}

	// 3. Stdlib --interface (.rti), --contracts (.contracts), and verdict (.theorem) files
	seenI := map[string]bool{}
	seenC := map[string]bool{}
	seenT := map[string]bool{}
	for _, d := range probeDirs {
		if matches, err := filepath.Glob(filepath.Join(d, "*.rti")); err == nil {
			for _, m := range matches {
				if isRegularFile(m) && !seenI[m] {
					seenI[m] = true
					env.StdInterfaces = append(env.StdInterfaces, m)
				}
			}
		}
		if matches, err := filepath.Glob(filepath.Join(d, "*.contracts")); err == nil {
			for _, m := range matches {
				if isRegularFile(m) && !seenC[m] {
					seenC[m] = true
					env.StdContracts = append(env.StdContracts, m)
				}
			}
		}
		if matches, err := filepath.Glob(filepath.Join(d, "*.theorem")); err == nil {
			for _, m := range matches {
				if isRegularFile(m) && !seenT[m] {
					seenT[m] = true
					env.StdTheorems = append(env.StdTheorems, m)
				}
			}
		}
	}
	sortDepsFirst(env.StdInterfaces)
	sortDepsFirst(env.StdContracts)
	sortDepsFirst(env.StdTheorems)

	// 4. --library-crates NAME,... (explicit env override, or derived from stdlib artifacts)
	if raw := strings.TrimSpace(os.Getenv("RATTLE_LIBRARY_CRATES")); raw != "" {
		for _, part := range strings.Split(raw, ",") {
			if name := strings.TrimSpace(part); name != "" {
				env.LibraryCrates = append(env.LibraryCrates, name)
			}
		}
	} else {
		seenLib := map[string]bool{}
		srcList := env.StdTheorems
		if len(srcList) == 0 {
			srcList = env.StdInterfaces
		}
		for _, p := range srcList {
			name := crateStem(p)
			if name != "" && !seenLib[name] {
				seenLib[name] = true
				env.LibraryCrates = append(env.LibraryCrates, name)
			}
		}
	}
	return env
}

// crateNameOf derives a valid Rattle crate identifier from a .noe path.
func crateNameOf(noePath string) string {
	base := strings.TrimSuffix(filepath.Base(noePath), filepath.Ext(noePath))
	var b strings.Builder
	for i := 0; i < len(base); i++ {
		c := base[i]
		if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_' || (i > 0 && c >= '0' && c <= '9') {
			b.WriteByte(c)
		} else {
			b.WriteByte('_')
		}
	}
	name := b.String()
	if name == "" {
		return "noether_translated"
	}
	if name[0] >= '0' && name[0] <= '9' {
		return "c_" + name
	}
	return name
}

// classifyRattleFailure distinguishes genuine rejections of the translated program
// (REFUTED) from CLI/usage errors, missing options, unknown subcommands, crashes,
// timeouts, or ambiguous tool failures (all of which stay UNKNOWN).
func classifyRattleFailure(ctx context.Context, err error, output string) (kernel.Status, string) {
	if errors.Is(ctx.Err(), context.DeadlineExceeded) || errors.Is(err, context.DeadlineExceeded) {
		return kernel.StatusUnknown, "UNKNOWN: external Rattle step timed out"
	}
	var ee *exec.ExitError
	if !errors.As(err, &ee) {
		return kernel.StatusUnknown, fmt.Sprintf("UNKNOWN: failed to invoke external Rattle binary: %v", err)
	}
	code := ee.ExitCode()
	if code < 0 || code >= 128 {
		return kernel.StatusUnknown, fmt.Sprintf("UNKNOWN: external Rattle binary crashed or was signalled (exit %d)", code)
	}

	low := strings.ToLower(output)

	// Tool/CLI/usage/internal/crash errors must stay UNKNOWN, never REFUTED.
	unknownMarkers := []string{
		"usage: rattle",
		"usage:",
		"unknown step",
		"unknown subcommand",
		"unknown option",
		"unknown flag",
		"unrecognized option",
		"needs a value",
		"--crate-name",
		"--logic-hashes",
		"--interface",
		"--library-crates",
		"this step needs",
		"doesn't have this step",
		"doesn't take",
		"error: internal:",
		"internal compiler error",
		"thread 'main' panicked",
		"panicked at",
		"segmentation fault",
		"sigsegv",
		"sigabrt",
		"command not found",
		"no such file or directory",
	}
	for _, m := range unknownMarkers {
		if strings.Contains(low, m) {
			return kernel.StatusUnknown, fmt.Sprintf("UNKNOWN: external Rattle CLI/usage/tool failure (exit %d): %s", code, strings.TrimSpace(output))
		}
	}

	// Only explicit rejection of the translated program's contracts, proofs, types,
	// syntax, or verdict maps to REFUTED.
	refutedMarkers := []string{
		"contract",
		"requires",
		"ensures",
		"verdict",
		"theorem",
		"proof",
		"unproved",
		"open goal",
		"refuted",
		"type error",
		"type mismatch",
		"mismatch",
		"overflow",
		"out of bounds",
		"syntax error",
		"parse error",
		"rejected",
		"main.rt:",
	}
	for _, m := range refutedMarkers {
		if strings.Contains(low, m) {
			return kernel.StatusRefuted, fmt.Sprintf("REFUTED: external Rattle rejected translated program (exit %d): %s", code, strings.TrimSpace(output))
		}
	}

	// Ambiguous nonzero exit stays conservatively UNKNOWN.
	return kernel.StatusUnknown, fmt.Sprintf("UNKNOWN: external Rattle exited %d without an explicit program rejection: %s", code, strings.TrimSpace(output))
}

// TranslateAndCheck discovers a Rattle installation under searchDirs (or DefaultSearchDirs)
// and delegates to TranslateAndCheckWithEnv.
func TranslateAndCheck(noePath string, searchDirs ...string) (Result, error) {
	return TranslateAndCheckWithEnv(noePath, DiscoverRattleEnv(searchDirs...))
}

// TranslateAndCheckWithEnv translates a .noe file to Rattle and runs Rattle's verified
// checking pipeline (contracts -> theorem -> verdict) when all required inputs
// (rattle binary, --logic-hashes, stdlib --interface, --contracts, and .theorem files)
// are present.
//
// If any required input is missing, it records UNKNOWN with a clear note without
// invoking Rattle in a way that would fail on usage.
//
// Exact commands invoked (per Rattle CLI compiler/cli/src/arguments.rt,
// compiler/cli/rattle/src/proofs.rt, and bazel/proofs.bzl):
//  1. rattle contracts --crate-name <NAME> [--library-crates <LIB_CRATES>] --output <TMP>/<NAME>.contracts --logic-hashes <LOGIC_HASHES> [--logic ...] [--checked-logic ...] --interface <STD.rti>... --contracts <STD.contracts>... <TMP>/src/main.rt
//  2. rattle theorem   --crate-name <NAME> [--library-crates <LIB_CRATES>] --output <TMP>/<NAME>.theorem   --logic-hashes <LOGIC_HASHES> [--logic ...] [--checked-logic ...] --interface <STD.rti>... --contracts <STD.contracts>... --contracts <TMP>/<NAME>.contracts <TMP>/src/main.rt
//  3. rattle verdict   --crate-name <NAME> [--library-crates <LIB_CRATES>] --output <TMP>/<NAME>.verdict   --logic-hashes <LOGIC_HASHES> [--logic ...] [--checked-logic ...] <STD_1.theorem>... <STD_N.theorem> <TMP>/<NAME>.theorem
//
// Epistemic rules:
//   - Missing binary/inputs, usage error, unknown subcommand, timeout, or crash -> UNKNOWN.
//   - Explicit contract/theorem/verdict/type/syntax rejection -> REFUTED.
//   - All steps exit 0 -> CHECKED (never Noether PROVED or CERTIFIED).
func TranslateAndCheckWithEnv(noePath string, env RattleEnv) (Result, error) {
	res, err := TranslateFile(noePath)
	if err != nil {
		return Result{}, err
	}
	res.CheckerPath = env.Binary

	if missing := env.MissingPrerequisites(); len(missing) > 0 {
		res.CheckerStatus = kernel.StatusUnknown
		res.CheckerNote = fmt.Sprintf(
			"UNKNOWN / not checked: missing required Rattle inputs (%s); AnTT checks .antt files, not .rt source",
			strings.Join(missing, ", "),
		)
		return res, nil
	}

	tmp, err := os.MkdirTemp("", "noether-rattle-check-*")
	if err != nil {
		return res, err
	}
	defer os.RemoveAll(tmp)

	srcDir := filepath.Join(tmp, "src")
	if err := os.MkdirAll(srcDir, 0o755); err != nil {
		return res, err
	}
	if err := os.WriteFile(filepath.Join(tmp, "BUILD.bazel"), []byte(res.BuildBazel), 0o644); err != nil {
		return res, err
	}
	mainRt := filepath.Join(srcDir, "main.rt")
	if err := os.WriteFile(mainRt, []byte(res.RattleSource), 0o644); err != nil {
		return res, err
	}

	crateName := crateNameOf(noePath)
	contractsOut := filepath.Join(tmp, crateName+".contracts")
	theoremOut := filepath.Join(tmp, crateName+".theorem")
	verdictOut := filepath.Join(tmp, crateName+".verdict")

	commonHead := func(step, output string) []string {
		args := []string{step, "--crate-name", crateName}
		if len(env.LibraryCrates) > 0 {
			args = append(args, "--library-crates", strings.Join(env.LibraryCrates, ","))
		}
		args = append(args, "--output", output, "--logic-hashes", env.LogicHashes)
		for _, lib := range env.LogicLibs {
			args = append(args, "--logic", lib)
		}
		if env.CheckedLogic != "" {
			args = append(args, "--checked-logic", env.CheckedLogic)
		}
		return args
	}

	depFlags := make([]string, 0, 2*(len(env.StdInterfaces)+len(env.StdContracts)))
	for _, iface := range env.StdInterfaces {
		depFlags = append(depFlags, "--interface", iface)
	}
	for _, c := range env.StdContracts {
		depFlags = append(depFlags, "--contracts", c)
	}

	contractsArgs := append(commonHead("contracts", contractsOut), depFlags...)
	contractsArgs = append(contractsArgs, mainRt)

	theoremArgs := append(commonHead("theorem", theoremOut), depFlags...)
	theoremArgs = append(theoremArgs, "--contracts", contractsOut, mainRt)

	// Verdict links theorems in dependency-first order: standard library theorems first,
	// then the program's own theorem last.
	verdictArgs := append(commonHead("verdict", verdictOut), env.StdTheorems...)
	verdictArgs = append(verdictArgs, theoremOut)

	steps := [][]string{contractsArgs, theoremArgs, verdictArgs}

	for _, args := range steps {
		res.CheckerCommands = append(res.CheckerCommands, env.Binary+" "+strings.Join(args, " "))
		ctx, cancel := context.WithTimeout(context.Background(), CheckTimeout)
		cmd := exec.CommandContext(ctx, env.Binary, args...)
		cmd.Dir = tmp
		var out bytes.Buffer
		cmd.Stdout, cmd.Stderr = &out, &out
		runErr := cmd.Run()
		cancel()
		if runErr != nil {
			status, note := classifyRattleFailure(ctx, runErr, out.String())
			res.CheckerStatus = status
			res.CheckerNote = fmt.Sprintf("step %q: %s", args[0], note)
			return res, nil
		}
	}

	// External checker success is at most CHECKED, never Noether PROVED or CERTIFIED.
	res.CheckerStatus = kernel.StatusChecked
	res.CheckerNote = "external Rattle pipeline (contracts -> theorem -> verdict) exited 0 (outside minimal TCB; CHECKED, never Noether PROVED)"
	return res, nil
}
