package main

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"testing"

	"noether/internal/vade"
)

func findLeanForCLITest(t *testing.T) string {
	t.Helper()
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	if p, err := exec.LookPath("lean"); err == nil {
		return p
	}
	if home, err := os.UserHomeDir(); err == nil {
		cand := filepath.Join(home, ".elan", "bin", "lean")
		if info, serr := os.Stat(cand); serr == nil && !info.IsDir() {
			return cand
		}
	}
	t.Skip("lean binary not available on PATH or $HOME/.elan/bin/lean")
	return ""
}

func TestVADELeanProveSingleAndBatchOffline(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	dir := t.TempDir()
	libPath := filepath.Join(dir, "lemmas.jsonl")
	outDir := filepath.Join(dir, "proofs")

	// 1. Single-conjecture offline CLI mode.
	code := cmdVADE([]string{
		"lean-prove",
		"--name", "add_comm_nat",
		"--statement", "∀ a b : Nat, a + b = b + a",
		"--domain", "nat",
		"--library", libPath,
		"--out", outDir,
		"--proposer", "offline",
		"--lean-bin", leanBin,
		"--json",
	})
	if code != 0 {
		t.Fatalf("single lean-prove exit=%d, want 0", code)
	}

	// 2. Batch conjectures JSON file reusing existing library & persisting additions.
	batch := []vade.LeanConjecture{
		{Name: "double_even_mod2", Statement: "∀ n : Nat, (2 * n) % 2 = 0", Domain: "number_theory"},
		{Name: "triple_zero", Statement: "∀ n : Nat, 3 * 0 + n = n", Domain: "nat"},
	}
	batchBytes, err := json.Marshal(batch)
	if err != nil {
		t.Fatalf("marshal batch: %v", err)
	}
	batchPath := filepath.Join(dir, "conjectures.json")
	if err := os.WriteFile(batchPath, batchBytes, 0o644); err != nil {
		t.Fatalf("write batch: %v", err)
	}

	code = cmdVADE([]string{
		"lean-prove",
		"--conjectures", batchPath,
		"--library", libPath,
		"--out", outDir,
		"--proposer", "offline",
		"--lean-bin", leanBin,
		"--json",
	})
	if code != 0 {
		t.Fatalf("batch lean-prove exit=%d, want 0", code)
	}

	lib := vade.NewLemmaLibrary()
	if err := lib.LoadJSONL(libPath); err != nil {
		t.Fatalf("LoadJSONL(%q): %v", libPath, err)
	}
	names := lib.Names()
	if len(names) != 3 {
		t.Fatalf("expected 3 persisted lemmas, got %d (%v)", len(names), names)
	}
	want := []string{"add_comm_nat", "double_even_mod2", "triple_zero"}
	for i := range want {
		if names[i] != want[i] {
			t.Fatalf("lemma[%d]=%q, want %q", i, names[i], want[i])
		}
	}
}

func TestVADELeanProveMixedRefutesFalseClaim(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	dir := t.TempDir()
	libPath := filepath.Join(dir, "lemmas.jsonl")
	outDir := filepath.Join(dir, "proofs")

	batch := []vade.LeanConjecture{
		{Name: "even_mod2_ok", Statement: "∀ n : Nat, (2 * n) % 2 = 0", Domain: "number_theory"},
		{Name: "odd_mod2_false", Statement: "∀ n : Nat, (2 * n + 1) % 2 = 0", Domain: "number_theory"},
	}
	batchBytes, err := json.Marshal(batch)
	if err != nil {
		t.Fatalf("marshal batch: %v", err)
	}
	batchPath := filepath.Join(dir, "mixed.json")
	if err := os.WriteFile(batchPath, batchBytes, 0o644); err != nil {
		t.Fatalf("write batch: %v", err)
	}

	code := cmdVADE([]string{
		"lean-prove",
		"--conjectures", batchPath,
		"--library", libPath,
		"--out", outDir,
		"--proposer", "offline",
		"--lean-bin", leanBin,
		"--json",
	})
	if code != 1 {
		t.Fatalf("mixed lean-prove exit=%d, want 1 (one REFUTED)", code)
	}

	lib := vade.NewLemmaLibrary()
	if err := lib.LoadJSONL(libPath); err != nil {
		t.Fatalf("LoadJSONL(%q): %v", libPath, err)
	}
	names := lib.Names()
	if len(names) != 1 || names[0] != "even_mod2_ok" {
		t.Fatalf("expected only even_mod2_ok persisted, got %v", names)
	}
	if _, err := os.Stat(filepath.Join(outDir, "odd_mod2_false_refuted.lean")); err != nil {
		t.Fatalf("expected refutation file odd_mod2_false_refuted.lean to exist: %v", err)
	}
}

func TestVADELeanProveDecomposeConjunction(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	dir := t.TempDir()
	libPath := filepath.Join(dir, "lemmas.jsonl")
	outDir := filepath.Join(dir, "proofs")

	code := cmdVADE([]string{
		"lean-prove",
		"--name", "even_and_listlen_cli",
		"--statement", "∀ n : Nat, (2 * n) % 2 = 0 ∧ [n, n].length = 2",
		"--domain", "number_theory",
		"--library", libPath,
		"--out", outDir,
		"--proposer", "offline",
		"--decompose=true",
		"--lean-bin", leanBin,
		"--json",
	})
	if code != 0 {
		t.Fatalf("decompose lean-prove exit=%d, want 0", code)
	}

	lib := vade.NewLemmaLibrary()
	if err := lib.LoadJSONL(libPath); err != nil {
		t.Fatalf("LoadJSONL(%q): %v", libPath, err)
	}
	names := lib.Names()
	if len(names) != 3 {
		t.Fatalf("expected 3 lemmas persisted (left, right, main), got %d (%v)", len(names), names)
	}
}

func TestVADELeanProveStrategyMemoryAndRetrieval(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	dir := t.TempDir()
	libPath := filepath.Join(dir, "lemmas.jsonl")
	memPath := filepath.Join(dir, "strategy.jsonl")
	outDir := filepath.Join(dir, "proofs")

	code := cmdVADE([]string{
		"lean-prove",
		"--name", "strat_even2_mod2",
		"--statement", "∀ n : Nat, (2 * n) % 2 = 0",
		"--domain", "number_theory",
		"--library", libPath,
		"--strategy-memory", memPath,
		"--max-context-lemmas", "8",
		"--out", outDir,
		"--proposer", "offline",
		"--lean-bin", leanBin,
		"--json",
	})
	if code != 0 {
		t.Fatalf("strategy-memory lean-prove exit=%d, want 0", code)
	}

	mem := vade.NewStrategyMemory()
	if err := mem.LoadJSONL(memPath); err != nil {
		t.Fatalf("LoadJSONL strategy memory %q failed: %v", memPath, err)
	}
	if mem.Len() == 0 {
		t.Fatal("expected at least 1 recorded strategy in strategy.jsonl")
	}
}
