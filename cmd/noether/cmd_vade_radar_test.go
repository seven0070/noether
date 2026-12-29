package main

import (
	"bytes"
	"encoding/json"
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/vade"
)

func TestVADERadarHelpAndReadOnlyCLI(t *testing.T) {
	// Verify vade help lists radar subcommand.
	origStderr := os.Stderr
	r, w, err := os.Pipe()
	if err != nil {
		t.Fatalf("os.Pipe: %v", err)
	}
	os.Stderr = w
	helpCode := cmdVADE([]string{"help"})
	_ = w.Close()
	os.Stderr = origStderr
	var buf bytes.Buffer
	_, _ = io.Copy(&buf, r)
	_ = r.Close()
	if helpCode != 0 {
		t.Fatalf("vade help exit=%d, want 0", helpCode)
	}
	if !strings.Contains(buf.String(), "radar") {
		t.Fatalf("expected 'radar' in vade help output")
	}

	// Invalid --timeout=0 must fail cleanly with exit 2.
	if code := cmdVADE([]string{"radar", "--timeout=0"}); code != 2 {
		t.Fatalf("radar --timeout=0 exit=%d, want 2", code)
	}

	// Read-only radar must work without Lean and emit valid OTLP + digest artifacts.
	tmpHome := t.TempDir()
	outDir := filepath.Join(t.TempDir(), "radar_ro")
	lakeDir := filepath.Join("..", "..", "substrate")
	code, out := captureStdoutForVADECoveringTest(t, func() int {
		return cmdVADE([]string{
			"radar",
			"--home=" + tmpHome,
			"--out=" + outDir,
			"--lake-dir=" + lakeDir,
			"--seed=42",
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("read-only vade radar exit=%d, want 0\nstdout:\n%s", code, out)
	}

	var digest vade.ResearchRadarDigest
	if err := json.Unmarshal([]byte(out), &digest); err != nil {
		t.Fatalf("unmarshal radar digest JSON: %v\nstdout:\n%s", err, out)
	}
	if err := vade.VerifyResearchRadarDigest(&digest); err != nil {
		t.Fatalf("VerifyResearchRadarDigest failed: %v", err)
	}
	if !digest.ActiveLibraryIntact || !digest.OpenConjectureHonesty || len(digest.OpenConjectureStatuses) != 12 {
		t.Fatalf("unexpected read-only radar digest: %+v", digest)
	}
	if digest.SpanCount < 1 {
		t.Fatalf("expected SpanCount>=1, got %d", digest.SpanCount)
	}
	for _, p := range []string{digest.TracesPath, digest.MetricsPath, digest.DigestJSONPath, digest.DigestMDPath} {
		if _, serr := os.Stat(p); serr != nil {
			t.Fatalf("expected artifact %q to exist: %v", p, serr)
		}
	}
}

func TestVADERadarCompoundDemoCLI(t *testing.T) {
	leanBin := findLeanForCLITest(t)

	tmpHome := t.TempDir()
	outDir := filepath.Join(t.TempDir(), "radar_compound_cli")
	lakeDir := filepath.Join("..", "..", "substrate")

	code, out := captureStdoutForVADECoveringTest(t, func() int {
		return cmdVADE([]string{
			"radar",
			"--home=" + tmpHome,
			"--run-compound-demo=true",
			"--out=" + outDir,
			"--lean-bin=" + leanBin,
			"--lake-dir=" + lakeDir,
			"--seed=42",
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("vade radar --run-compound-demo exit=%d, want 0\nstdout:\n%s", code, out)
	}

	var digest vade.ResearchRadarDigest
	if err := json.Unmarshal([]byte(out), &digest); err != nil {
		t.Fatalf("unmarshal compound demo radar digest JSON: %v\nstdout:\n%s", err, out)
	}
	if err := vade.VerifyResearchRadarDigest(&digest); err != nil {
		t.Fatalf("VerifyResearchRadarDigest failed: %v", err)
	}
	if digest.ActiveLibraryHash == "" || digest.ActiveLibraryModules != 2 || !digest.ActiveLibraryIntact {
		t.Fatalf("unexpected active library state: hash=%q modules=%d intact=%v",
			digest.ActiveLibraryHash, digest.ActiveLibraryModules, digest.ActiveLibraryIntact)
	}
	if digest.VerifiedWins < 2 || digest.BlockedTraps < 1 || digest.FalsePromotions != 0 {
		t.Fatalf("unexpected signal counts: wins=%d blocked=%d false=%d",
			digest.VerifiedWins, digest.BlockedTraps, digest.FalsePromotions)
	}
	if digest.SpanCount < 6 {
		t.Fatalf("expected SpanCount>=6, got %d", digest.SpanCount)
	}
	if !digest.OpenConjectureHonesty || len(digest.OpenConjectureStatuses) != 12 {
		t.Fatalf("expected 12/12 OPEN_UNSOLVED honesty")
	}

	// Verify traces.otlp.json parses as valid OTLP resourceSpans.
	rawTraces, err := os.ReadFile(digest.TracesPath)
	if err != nil {
		t.Fatalf("read traces.otlp.json: %v", err)
	}
	var env vade.OTLPResourceSpansEnvelope
	if err := json.Unmarshal(rawTraces, &env); err != nil {
		t.Fatalf("unmarshal traces.otlp.json: %v", err)
	}
	if len(env.ResourceSpans) != 1 || len(env.ResourceSpans[0].ScopeSpans) != 1 || len(env.ResourceSpans[0].ScopeSpans[0].Spans) < 6 {
		t.Fatalf("unexpected OTLP resourceSpans envelope: %+v", env)
	}

	// Verify lib-status --verify --json confirms the 2-module chained library.
	stCode, stOut := captureStdoutForVADECoveringTest(t, func() int {
		return cmdVADE([]string{"lib-status", "--home=" + tmpHome, "--verify=true", "--json"})
	})
	if stCode != 0 {
		t.Fatalf("lib-status --verify exit=%d, want 0\nstdout:\n%s", stCode, stOut)
	}
	var st vade.LibraryStatusReport
	if err := json.Unmarshal([]byte(stOut), &st); err != nil {
		t.Fatalf("unmarshal lib-status JSON: %v", err)
	}
	if !st.Intact || !st.LedgerIntact || st.ModuleCount != 2 {
		t.Fatalf("unexpected lib-status after compound demo: %+v", st)
	}
}
