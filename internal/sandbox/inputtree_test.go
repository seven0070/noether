package sandbox

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestInputTreePreservesLayout(t *testing.T) {
	src := t.TempDir()
	a := filepath.Join(src, "a.txt")
	b := filepath.Join(src, "b.txt")
	os.WriteFile(a, []byte("top"), 0o644)
	os.WriteFile(b, []byte("deep"), 0o644)
	r := RunInSandbox(SandboxSpec{
		Argv:      []string{"/bin/cat", "a.txt", "lib/inner/b.txt"},
		InputTree: []TreeInput{{Host: a, Rel: "a.txt"}, {Host: b, Rel: "lib/inner/b.txt"}},
	})
	if r.Error != "" || r.ExitCode != 0 || r.Stdout != "topdeep" {
		t.Fatalf("tree not copied with layout: %+v", r)
	}
	if !r.SandboxCleaned {
		t.Fatal("sandbox dir not cleaned")
	}
}

func TestInputTreeRefusesUnsafePathsAndSymlinks(t *testing.T) {
	src := t.TempDir()
	f := filepath.Join(src, "f.txt")
	os.WriteFile(f, []byte("x"), 0o644)
	link := filepath.Join(src, "link.txt")
	if err := os.Symlink(f, link); err != nil {
		t.Skip(err)
	}
	for name, in := range map[string]TreeInput{
		"dotdot":    {Host: f, Rel: "../escape.txt"},
		"nested..":  {Host: f, Rel: "a/../../escape.txt"},
		"absolute":  {Host: f, Rel: "/tmp/abs.txt"},
		"empty":     {Host: f, Rel: ""},
		"backslash": {Host: f, Rel: "a\\b.txt"},
		"symlink":   {Host: link, Rel: "ok.txt"},
		"dir":       {Host: src, Rel: "ok.txt"},
	} {
		r := RunInSandbox(SandboxSpec{Argv: []string{"/bin/true"}, InputTree: []TreeInput{in}})
		if r.Error == "" || !strings.Contains(r.Error, "copy input tree") || r.ExitCode != -1 {
			t.Fatalf("%s: unsafe tree input must abort before executing: %+v", name, r)
		}
	}
}
