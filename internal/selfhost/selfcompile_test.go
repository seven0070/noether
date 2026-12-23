package selfhost

import (
	"path/filepath"
	"os"
	"os/exec"
	"testing"

	"noether/internal/codegen"

	"noether/internal/kernel"
)

func TestGenuineSelfHostFixedPoint(t *testing.T) {
	if testing.Short() {
		t.Skip("genuine self-host fixed point skipped in -short mode")
	}
	bin := noetherBin
	compilerV2 := filepath.Join("..", "..", "bootstrap", "selfhost_v2.noe")
	res, err := RunSelfCompileFixedPoint(bin, compilerV2)
	if err != nil {
		t.Fatalf("RunSelfCompileFixedPoint failed: %v", err)
	}
	if res.Status != kernel.StatusChecked {
		t.Fatalf("epistemic status must be CHECKED, got %s", res.Status)
	}
	if !res.Stage2EqStage3 {
		t.Fatalf("Stage-2 != Stage-3")
	}
	if !res.Stage3DemoEqStage0 {
		t.Fatalf("Stage-3 demo Go != Stage-0 interpreter Go")
	}
	if !res.DemoOutputMatches {
		t.Fatalf("demo output mismatch: got %q want %q", res.DemoOutput, res.ExpectedDemoOutput)
	}
	t.Logf("GENUINE SELF-HOST FIXED POINT CHECKED: Stage-2 == Stage-3 (%d bytes, sha256=%s); Stage-3 demo == Stage-0; demo stdout=%q; elapsed=%s",
		res.Stage2GoBytes, res.Stage2GoSHA256, res.DemoOutput, res.Duration)
}

func TestSelfHostV2ExtendedCoverage(t *testing.T) {
	srcPath := filepath.Join("..", "..", "bootstrap", "selfhost_v2.noe")
	compilerBytes, err := os.ReadFile(srcPath)
	if err != nil {
		t.Fatalf("read selfhost_v2.noe: %v", err)
	}
	prog := `theorem dummy(x: Int) { x == x } by poly
const LIMIT: Int = 10
let mut total: Int = 0
for i in 1..=LIMIT {
  if i == 3 {
    continue
  }
  if i == 8 {
    break
  }
  total = total + i
}
assert(total == 25, "sum 1..7 without 3 must be 25")
assert_eq(abs(-7), 7, "abs")
assert_eq(min(4, 9), 4, "min")
assert_eq(max(4, 9), 9, "max")
println("extended_ok:", total, abs(-7), min(4, 9), max(4, 9))
`
	embedded, err := EmbedProgramV2(string(compilerBytes), prog)
	if err != nil {
		t.Fatalf("EmbedProgramV2: %v", err)
	}
	res, err := codegen.EmitGoSource("selfhost_v2_ext.noe", embedded)
	if err != nil {
		t.Fatalf("EmitGoSource: %v", err)
	}
	dir := t.TempDir()
	compilerBin := filepath.Join(dir, "shc")
	if err := codegen.BuildGoBinary(res.GoSource, compilerBin); err != nil {
		t.Fatalf("BuildGoBinary(compiler): %v", err)
	}
	emittedGo, err := exec.Command(compilerBin).CombinedOutput()
	if err != nil {
		t.Fatalf("run selfhost_v2 compiler: %v\n%s", err, emittedGo)
	}
	progBin := filepath.Join(dir, "prog")
	if err := codegen.BuildGoBinary(string(emittedGo), progBin); err != nil {
		t.Fatalf("BuildGoBinary(emitted): %v\n%s", err, emittedGo)
	}
	out, err := exec.Command(progBin).CombinedOutput()
	if err != nil {
		t.Fatalf("run emitted prog: %v\n%s", err, out)
	}
	want := "extended_ok: 25 7 4 9\n"
	if string(out) != want {
		t.Fatalf("stdout = %q, want %q", string(out), want)
	}
}
