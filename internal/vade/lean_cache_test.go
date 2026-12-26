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
