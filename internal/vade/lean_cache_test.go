package vade

import (
	"context"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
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

func TestLeanSubprocessTimeoutAndProcessGroupCleanup(t *testing.T) {
	dir := t.TempDir()
	pidFile := filepath.Join(dir, "child.pid")
	hangBin := filepath.Join(dir, "fake_lean_hang.sh")
	script := fmt.Sprintf("#!/bin/sh\nsleep 30 &\necho $! > %q\nwait\n", pidFile)
	if err := os.WriteFile(hangBin, []byte(script), 0o755); err != nil {
		t.Fatalf("write fake lean script: %v", err)
	}
	leanPath := filepath.Join(dir, "thm.lean")
	if err := os.WriteFile(leanPath, []byte("theorem ok : True := by trivial\n"), 0o644); err != nil {
		t.Fatalf("write lean file: %v", err)
	}

	t.Run("RunLeanCheckContext", func(t *testing.T) {
		ctx, cancel := context.WithTimeout(context.Background(), 250*time.Millisecond)
		defer cancel()
		start := time.Now()
		_, err := RunLeanCheckContext(ctx, hangBin, leanPath, "ok")
		elapsed := time.Since(start)
		if !errors.Is(err, context.DeadlineExceeded) {
			t.Fatalf("expected context.DeadlineExceeded, got %v", err)
		}
		if elapsed > 5*time.Second {
			t.Fatalf("timeout took too long: %s", elapsed)
		}
		// Give kernel a moment to reap killed child process group.
		time.Sleep(50 * time.Millisecond)
		if pidBytes, rerr := os.ReadFile(pidFile); rerr == nil {
			pid := strings.TrimSpace(string(pidBytes))
			if pid != "" {
				if _, statErr := os.Stat(filepath.Join("/proc", pid)); statErr == nil {
					t.Fatalf("child process %s survived process-group kill", pid)
				}
			}
		}
	})

	t.Run("RunLeanCheckWithLeanPathContext", func(t *testing.T) {
		ctx, cancel := context.WithTimeout(context.Background(), 250*time.Millisecond)
		defer cancel()
		start := time.Now()
		_, err := RunLeanCheckWithLeanPathContext(ctx, hangBin, leanPath, "ok", dir)
		if !errors.Is(err, context.DeadlineExceeded) {
			t.Fatalf("expected context.DeadlineExceeded, got %v", err)
		}
		if time.Since(start) > 5*time.Second {
			t.Fatalf("timeout took too long: %s", time.Since(start))
		}
	})

	t.Run("CompilePreambleContext", func(t *testing.T) {
		cacheDir := filepath.Join(dir, "cache")
		cache := NewLeanPreambleCache(cacheDir)
		ctx, cancel := context.WithTimeout(context.Background(), 250*time.Millisecond)
		defer cancel()
		_, _, err := cache.CompilePreambleContext(ctx, hangBin, "theorem p : True := by trivial\n")
		if !errors.Is(err, context.DeadlineExceeded) {
			t.Fatalf("expected context.DeadlineExceeded, got %v", err)
		}
		entries, rerr := os.ReadDir(cacheDir)
		if rerr != nil {
			t.Fatalf("readdir cache: %v", rerr)
		}
		if len(entries) != 0 {
			t.Fatalf("expected failed compile temp files cleaned up, got %d entries", len(entries))
		}
	})
}

func TestLeanPreambleCacheEvictionSingleflightAndSnapshots(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	t.Run("BoundedLRUEviction", func(t *testing.T) {
		cacheDir := t.TempDir()
		cache := NewLeanPreambleCache(cacheDir)
		cache.SetMaxEntries(2)

		var mods []string
		for i := 0; i < 4; i++ {
			pre := fmt.Sprintf("theorem lru_%d : ∀ n : Nat, n + %d = %d + n := by\n  omega\n", i, i, i)
			mod, _, err := cache.CompilePreambleContext(ctx, leanBin, pre)
			if err != nil {
				t.Fatalf("compile lru_%d failed: %v", i, err)
			}
			mods = append(mods, mod)
			time.Sleep(15 * time.Millisecond)
		}
		entries, err := os.ReadDir(cacheDir)
		if err != nil {
			t.Fatalf("readdir: %v", err)
		}
		oleanCount := 0
		for _, e := range entries {
			if strings.HasSuffix(e.Name(), ".olean") {
				oleanCount++
			}
		}
		if oleanCount > 2 {
			t.Fatalf("expected <= 2 cached .olean files, got %d", oleanCount)
		}
		// Most recently compiled module must be retained.
		if _, err := os.Stat(filepath.Join(cacheDir, mods[len(mods)-1]+".olean")); err != nil {
			t.Fatalf("expected newest module %s retained, got %v", mods[len(mods)-1], err)
		}
	})

	t.Run("SingleflightConcurrentCompile", func(t *testing.T) {
		cacheDir := t.TempDir()
		cache := NewLeanPreambleCache(cacheDir)
		pre := "theorem sf_comm : ∀ a b : Nat, a + b = b + a := by\n  omega\n"
		const workers = 4
		errs := make(chan error, workers)
		mods := make(chan string, workers)
		for i := 0; i < workers; i++ {
			go func() {
				mod, _, err := cache.CompilePreambleContext(ctx, leanBin, pre)
				errs <- err
				mods <- mod
			}()
		}
		var first string
		for i := 0; i < workers; i++ {
			if err := <-errs; err != nil {
				t.Fatalf("concurrent compile failed: %v", err)
			}
			m := <-mods
			if first == "" {
				first = m
			} else if m != first {
				t.Fatalf("mismatched concurrent mod names: %q vs %q", m, first)
			}
		}
		hits, misses := cache.Stats()
		if misses != 1 || hits != workers-1 {
			t.Fatalf("expected singleflight misses=1 hits=%d, got misses=%d hits=%d", workers-1, misses, hits)
		}
	})

	t.Run("ResolveSnapshotReuseGrowthAndSoundness", func(t *testing.T) {
		cacheDir := t.TempDir()
		cache := NewLeanPreambleCache(cacheDir)
		cache.SetMinSnapshotLemmas(2)
		cache.SetGrowthThreshold(3)

		mk := func(i int) VerifiedLemma {
			return VerifiedLemma{
				Name:      fmt.Sprintf("snap_l_%d", i),
				Statement: fmt.Sprintf("∀ n : Nat, n + %d = %d + n", i, i),
				ProofBody: "omega",
			}
		}
		base := []VerifiedLemma{mk(1), mk(2)}
		// First call compiles base snapshot (misses=1).
		mod1, dir1, inline1, exact1, err := cache.ResolvePreambleContext(ctx, leanBin, base, "NoetherPrime 2")
		if err != nil {
			t.Fatalf("ResolvePreambleContext(base) failed: %v", err)
		}
		if mod1 == "" || dir1 != cacheDir || !strings.Contains(inline1, "def NoetherPrime") || exact1 {
			t.Fatalf("unexpected base resolve: mod=%q dir=%q exact=%v inline=%q", mod1, dir1, exact1, inline1)
		}
		// Growing by 1 (< growthThreshold=3) MUST reuse mod1 with inline delta (no recompile).
		plus1 := []VerifiedLemma{mk(1), mk(2), mk(3)}
		mod2, _, inline2, exact2, err := cache.ResolvePreambleContext(ctx, leanBin, plus1, "True")
		if err != nil {
			t.Fatalf("ResolvePreambleContext(plus1) failed: %v", err)
		}
		if mod2 != mod1 || exact2 || !strings.Contains(inline2, "theorem snap_l_3") {
			t.Fatalf("expected snapshot reuse with snap_l_3 inline: mod2=%q exact=%v inline=%q", mod2, exact2, inline2)
		}
		_, misses := cache.Stats()
		if misses != 1 {
			t.Fatalf("expected 0 extra compiles during throttled growth, got misses=%d", misses)
		}
		// Verify Lean compiles and passes axiom audit using mod2 + inline2.
		thmPath := filepath.Join(t.TempDir(), "use_snap.lean")
		src := fmt.Sprintf("import %s\n\n%stheorem use_snap : ∀ n : Nat, n + 3 = 3 + n := by\n  exact snap_l_3\n", mod2, inline2)
		if err := os.WriteFile(thmPath, []byte(src), 0o644); err != nil {
			t.Fatalf("write use_snap: %v", err)
		}
		if _, err := RunLeanCheckWithLeanPath(leanBin, thmPath, "use_snap", cacheDir); err != nil {
			t.Fatalf("RunLeanCheckWithLeanPath(use_snap) failed: %v", err)
		}
		// Modifying lemma 1 invalidates subset reuse (soundness: never reuse stale snapshot).
		mutated := []VerifiedLemma{
			{Name: "snap_l_1", Statement: "∀ n : Nat, n + 10 = 10 + n", ProofBody: "omega"},
			mk(2),
			mk(3),
		}
		mod3, _, _, _, err := cache.ResolvePreambleContext(ctx, leanBin, mutated, "True")
		if err != nil {
			t.Fatalf("ResolvePreambleContext(mutated) failed: %v", err)
		}
		if mod3 == mod1 {
			t.Fatalf("stale snapshot %q was reused after lemma content mutation", mod1)
		}
	})
}
