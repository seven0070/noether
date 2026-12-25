package vade

import (
	"fmt"
	"os"
	"path/filepath"
	"testing"
)

func TestLeanPreambleCacheHitAndAxiomAudit(t *testing.T) {
	leanBin := findLeanBinary(t)
	cacheDir := t.TempDir()
	cache := NewLeanPreambleCache(cacheDir)

	preamble := "" +
		"theorem cached_even2 : ∀ n : Nat, (2 * n) % 2 = 0 := by\n  omega\n\n" +
		"theorem cached_add_comm : ∀ a b : Nat, a + b = b + a := by\n  omega\n\n" +
		"theorem cached_zero : ∀ n : Nat, n + 0 = n := by\n  omega\n"

	mod1, dir1, err := cache.CompilePreamble(leanBin, preamble)
	if err != nil {
		t.Fatalf("CompilePreamble (miss) failed: %v", err)
	}
	if mod1 == "" || dir1 != cacheDir {
		t.Fatalf("unexpected cache result: mod=%q dir=%q", mod1, dir1)
	}
	hits, misses := cache.Stats()
	if hits != 0 || misses != 1 {
		t.Fatalf("expected hits=0 misses=1, got hits=%d misses=%d", hits, misses)
	}

	// Second call with identical preamble MUST be a cache hit.
	mod2, dir2, err := cache.CompilePreamble(leanBin, preamble)
	if err != nil {
		t.Fatalf("CompilePreamble (hit) failed: %v", err)
	}
	if mod2 != mod1 || dir2 != dir1 {
		t.Fatalf("cache hit mismatch: (%q,%q) vs (%q,%q)", mod2, dir2, mod1, dir1)
	}
	hits, misses = cache.Stats()
	if hits != 1 || misses != 1 {
		t.Fatalf("expected hits=1 misses=1, got hits=%d misses=%d", hits, misses)
	}

	// Dependent theorem importing cached module must verify + pass #print axioms.
	thmPath := filepath.Join(t.TempDir(), "use_cached.lean")
	src := fmt.Sprintf("import %s\ntheorem use_cached : ∀ n : Nat, (2 * n) %% 2 = 0 := by\n  exact cached_even2\n", mod1)
	if err := os.WriteFile(thmPath, []byte(src), 0o644); err != nil {
		t.Fatalf("write theorem: %v", err)
	}
	axLine, err := RunLeanCheckWithLeanPath(leanBin, thmPath, "use_cached", dir1)
	if err != nil {
		t.Fatalf("RunLeanCheckWithLeanPath failed: %v", err)
	}
	if axLine == "" {
		t.Fatal("expected verified axiom output line")
	}
}
