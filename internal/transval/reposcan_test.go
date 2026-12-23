package transval

import (
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"

	"noether/internal/kernel"
)

// repoNoeFiles lists the real .noe programs shipped in the repository that Level-6 codegen
// is meant to be evaluated against.
func repoNoeFiles(t *testing.T) []string {
	t.Helper()
	root := filepath.Join("..", "..")
	var files []string
	for _, pat := range []string{"examples/*.noe", "bootstrap/*.noe", "docs/wasm-demo/*.noe", "testdata/pass/*.noe"} {
		m, err := filepath.Glob(filepath.Join(root, pat))
		if err != nil {
			t.Fatal(err)
		}
		files = append(files, m...)
	}
	sort.Strings(files)
	return files
}

// TestRepoNoeScan runs ValidateBatch over every shipped .noe program and reports how many are
// CHECKED / UNKNOWN (unsupported by codegen) / REFUTED. A REFUTED verdict is a miscompilation and
// always fails the test; UNKNOWN is the honest "outside the supported subset" answer.
func TestRepoNoeScan(t *testing.T) {
	if testing.Short() {
		t.Skip("repo scan skipped in -short mode")
	}
	bin := noetherBin(t)
	files := repoNoeFiles(t)
	br, err := ValidateBatch(bin, files, "")
	if err != nil {
		t.Fatal(err)
	}
	var sb strings.Builder
	for _, r := range br.Reports {
		detail := r.Detail
		if len(detail) > 160 {
			detail = detail[:160] + "..."
		}
		sb.WriteString("  " + string(r.VerifiedStatus) + "  " + filepath.ToSlash(r.File) + "  " + strings.ReplaceAll(detail, "\n", " ") + "\n")
	}
	t.Logf("repo scan: total=%d CHECKED=%d UNKNOWN=%d REFUTED=%d overall=%s\n%s", br.Total, br.Checked, br.Unknown, br.Refuted, br.OverallStatus, sb.String())
	if os.Getenv("NOETHER_REPO_SCAN_OUT") != "" {
		_ = os.WriteFile(os.Getenv("NOETHER_REPO_SCAN_OUT"), []byte(sb.String()), 0o644)
	}
	for _, r := range br.Reports {
		if r.VerifiedStatus == kernel.StatusRefuted {
			t.Errorf("REFUTED (miscompilation): %s: %s", r.File, r.Detail)
		}
		if r.VerifiedStatus == kernel.StatusProved {
			t.Errorf("bounded validation reported PROVED for %s", r.File)
		}
	}
}
