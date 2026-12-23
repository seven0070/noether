package selfhost

import (
	"path/filepath"
	"testing"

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
