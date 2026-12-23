package selfhost

import (
	"bytes"
	"fmt"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"time"

	"noether/internal/codegen"
	"noether/internal/kernel"
)

// SelfCompileScope is the honest scope statement for genuine Stage-2 / Stage-3 self-compilation.
const SelfCompileScope = "Genuine Self-Hosting Compiler Bootstrap (selfhost_v2.noe): .noe-written compiler " +
	"(records, functions, lists, while, if/else) compiles its own full source; Stage-2 and Stage-3 " +
	"emitted Go match byte-for-byte; CHECKED (differential execution + fixed point), never PROVED"

// SelfCompileResult records the outcome of the Stage-0 -> Stage-1 -> Stage-2 -> Stage-3 fixed-point bootstrap.
type SelfCompileResult struct {
	Status             kernel.Status `json:"status"` // always CHECKED
	Scope              string        `json:"scope"`
	CompilerSHA256     string        `json:"compiler_sha256"`
	Stage2GoSHA256     string        `json:"stage2_go_sha256"`
	Stage3GoSHA256     string        `json:"stage3_go_sha256"`
	Stage2GoBytes      int           `json:"stage2_go_bytes"`
	Stage3GoBytes      int           `json:"stage3_go_bytes"`
	Stage2EqStage3     bool          `json:"stage2_eq_stage3"`
	Stage3DemoEqStage0 bool          `json:"stage3_demo_eq_stage0"`
	DemoOutputMatches  bool          `json:"demo_output_matches"`
	DemoOutput         string        `json:"demo_output"`
	ExpectedDemoOutput string        `json:"expected_demo_output"`
	Duration           time.Duration `json:"duration_ns"`
}

var srcV2Re = regexp.MustCompile("(?s)let SRC(?::\\s*\\[Int\\])?\\s*=\\s*\\[(.*?)\\]")

// EmbedProgramV2 replaces the embedded program in selfhost_v2.noe using typed `let SRC: [Int] = [...]`.
func EmbedProgramV2(compilerSrc, program string) (string, error) {
	loc := embedRe.FindStringSubmatchIndex(compilerSrc)
	if loc == nil {
		return "", fmt.Errorf("selfhost: embedded-program markers not found")
	}
	var b strings.Builder
	b.WriteString("let SRC: [Int] = [")
	for i := 0; i < len(program); i++ {
		c := program[i]
		if c > 126 || (c < 32 && c != '\n' && c != '\t' && c != '\r') {
			return "", fmt.Errorf("selfhost: program byte %d at offset %d is not printable ASCII", c, i)
		}
		if i%24 == 0 {
			b.WriteString("\n  ")
		}
		b.WriteString(strconv.Itoa(int(c)))
		if i != len(program)-1 {
			b.WriteString(", ")
		}
	}
	b.WriteString("\n]\n")
	return compilerSrc[:loc[3]] + b.String() + compilerSrc[loc[4]:], nil
}

// ExtractProgramV2 decodes the embedded program from selfhost_v2.noe.
func ExtractProgramV2(compilerSrc string) (string, error) {
	blk := embedRe.FindString(compilerSrc)
	if blk == "" {
		return "", fmt.Errorf("selfhost: embedded-program markers not found")
	}
	m := srcV2Re.FindStringSubmatch(blk)
	if m == nil {
		return "", fmt.Errorf("selfhost: let SRC: [Int] = [...] not found in embedded block")
	}
	var out []byte
	for _, f := range strings.Split(m[1], ",") {
		f = strings.TrimSpace(f)
		if f == "" {
			continue
		}
		n, err := strconv.Atoi(f)
		if err != nil || n < 0 || n > 126 {
			return "", fmt.Errorf("selfhost: bad character code %q in SRC", f)
		}
		out = append(out, byte(n))
	}
	return string(out), nil
}

// RunSelfCompileFixedPoint executes the genuine Stage-0 -> Stage-1 -> Stage-2 -> Stage-3 fixed-point bootstrap.
func RunSelfCompileFixedPoint(noetherBin, compilerV2Path string) (*SelfCompileResult, error) {
	tStart := time.Now()
	c0Bytes, err := os.ReadFile(compilerV2Path)
	if err != nil {
		return nil, fmt.Errorf("selfhost: %w", err)
	}
	c0 := string(c0Bytes)
	res := &SelfCompileResult{
		Status:         kernel.StatusChecked,
		Scope:          SelfCompileScope,
		CompilerSHA256: sha(c0Bytes),
	}

	demoProg, err := ExtractProgramV2(c0)
	if err != nil {
		return res, err
	}

	work, err := os.MkdirTemp("", "noether-selfhost-v2-*")
	if err != nil {
		return res, err
	}
	defer os.RemoveAll(work)

	demoNoe := filepath.Join(work, "demo.noe")
	if err := os.WriteFile(demoNoe, []byte(demoProg), 0o644); err != nil {
		return res, err
	}
	expectedDemo, err := RunInterpreter(noetherBin, demoNoe)
	if err != nil {
		return res, fmt.Errorf("selfhost: reference interpreter failed on demo: %w", err)
	}
	res.ExpectedDemoOutput = expectedDemo

	// Stage-0: reference interpreter runs C0 to compile demoProg.
	gS0Demo, err := RunInterpreter(noetherBin, compilerV2Path)
	if err != nil {
		return res, fmt.Errorf("selfhost: Stage-0 interpreter failed on C0: %w", err)
	}

	// Build C1 = Embed(C0, C0) and C2 = Embed(C0, C1).
	c1, err := EmbedProgramV2(c0, c0)
	if err != nil {
		return res, err
	}
	c2, err := EmbedProgramV2(c0, c1)
	if err != nil {
		return res, err
	}
	c1Path := filepath.Join(work, "c1.noe")
	c2Path := filepath.Join(work, "c2.noe")
	if err := os.WriteFile(c1Path, []byte(c1), 0o644); err != nil {
		return res, err
	}
	if err := os.WriteFile(c2Path, []byte(c2), 0o644); err != nil {
		return res, err
	}

	// Stage-1a: Go codegen builds stage1_c0 from C1; running it compiles C0 -> G_STAGE2.
	stage1C0 := filepath.Join(work, "stage1_c0")
	if _, err := BuildStage1(c1Path, stage1C0); err != nil {
		return res, fmt.Errorf("selfhost: Stage-1a build (C1) failed: %w", err)
	}
	gStage2, se, err := runCmd(work, stage1C0)
	if err != nil {
		return res, fmt.Errorf("selfhost: Stage-1a run failed: %v\n%s", err, truncate(se))
	}
	if hasSelfhostErrorLine(gStage2) {
		return res, fmt.Errorf("selfhost: Stage-1a emitted error:\n%s", truncate(gStage2))
	}
	if _, perr := parser.ParseFile(token.NewFileSet(), "stage2.go", gStage2, parser.AllErrors); perr != nil {
		return res, fmt.Errorf("selfhost: G_STAGE2 does not parse as Go: %w", perr)
	}
	res.Stage2GoBytes = len(gStage2)
	res.Stage2GoSHA256 = sha(gStage2)

	// Stage-1b: Go codegen builds stage1_c1 from C2; running it compiles C1 -> G_STAGE2_C1.
	stage1C1 := filepath.Join(work, "stage1_c1")
	if _, err := BuildStage1(c2Path, stage1C1); err != nil {
		return res, fmt.Errorf("selfhost: Stage-1b build (C2) failed: %w", err)
	}
	gStage2C1, se, err := runCmd(work, stage1C1)
	if err != nil {
		return res, fmt.Errorf("selfhost: Stage-1b run failed: %v\n%s", err, truncate(se))
	}
	if hasSelfhostErrorLine(gStage2C1) {
		return res, fmt.Errorf("selfhost: Stage-1b emitted error:\n%s", truncate(gStage2C1))
	}

	// Build Stage-2 binary from G_STAGE2_C1 (the compiler compiled BY ITSELF!).
	stage2Bin := filepath.Join(work, "stage2")
	if err := codegen.BuildGoBinary(string(gStage2C1), stage2Bin); err != nil {
		return res, fmt.Errorf("selfhost: Stage-2 build (from self-emitted Go) failed: %w", err)
	}

	// Run Stage-2: it compiles C0 (the compiler own full source!) -> G_STAGE3.
	gStage3, se, err := runCmd(work, stage2Bin)
	if err != nil {
		return res, fmt.Errorf("selfhost: Stage-2 run failed: %v\n%s", err, truncate(se))
	}
	res.Stage3GoBytes = len(gStage3)
	res.Stage3GoSHA256 = sha(gStage3)
	res.Stage2EqStage3 = bytes.Equal(gStage2, gStage3)
	if !res.Stage2EqStage3 {
		return res, fmt.Errorf("selfhost: Stage-2 and Stage-3 outputs differ at byte %d (sha %s vs %s)",
			firstDiff(string(gStage2), string(gStage3)), res.Stage2GoSHA256, res.Stage3GoSHA256)
	}

	// Build Stage-3 binary from G_STAGE3 and run it to compile demoProg.
	stage3Bin := filepath.Join(work, "stage3")
	if err := codegen.BuildGoBinary(string(gStage3), stage3Bin); err != nil {
		return res, fmt.Errorf("selfhost: Stage-3 build failed: %w", err)
	}
	gS3Demo, se, err := runCmd(work, stage3Bin)
	if err != nil {
		return res, fmt.Errorf("selfhost: Stage-3 run failed: %v\n%s", err, truncate(se))
	}
	res.Stage3DemoEqStage0 = string(gS3Demo) == gS0Demo
	if !res.Stage3DemoEqStage0 {
		return res, fmt.Errorf("selfhost: Stage-3 demo Go differs from Stage-0 interpreter Go at byte %d",
			firstDiff(string(gS3Demo), gS0Demo))
	}

	// Build and run the final demo binary emitted by Stage-3.
	demoBin := filepath.Join(work, "demo_bin")
	if err := codegen.BuildGoBinary(string(gS3Demo), demoBin); err != nil {
		return res, fmt.Errorf("selfhost: demo build from Stage-3 Go failed: %w", err)
	}
	demoOut, se, err := runCmd(work, demoBin)
	if err != nil {
		return res, fmt.Errorf("selfhost: demo binary failed: %v\n%s", err, truncate(se))
	}
	res.DemoOutput = string(demoOut)
	res.DemoOutputMatches = res.DemoOutput == expectedDemo
	if !res.DemoOutputMatches {
		return res, fmt.Errorf("selfhost: Stage-3 demo stdout %q != interpreter stdout %q", res.DemoOutput, expectedDemo)
	}
	res.Duration = time.Since(tStart)
	return res, nil
}

func hasSelfhostErrorLine(b []byte) bool {
	for _, line := range bytes.Split(b, []byte("\n")) {
		if bytes.HasPrefix(line, []byte(ErrorPrefix)) {
			return true
		}
	}
	return false
}
