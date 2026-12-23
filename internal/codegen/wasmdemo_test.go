package codegen

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// demoManifest is docs/wasm-demo/manifest.json: digests for every artifact plus the honest status.
type demoManifest struct {
	Status   string                 `json:"status"`
	Note     string                 `json:"note"`
	Programs map[string]demoProgram `json:"programs"`
}

type demoProgram struct {
	Source       string `json:"source"`
	Title        string `json:"title"`
	SourceSHA256 string `json:"source_sha256"`
	GoSHA256     string `json:"go_sha256"`
	WasmSHA256   string `json:"wasm_sha256"`
	Stdout       string `json:"expected_stdout"`
}

var demoPrograms = []struct{ name, src, title string }{
	{"demo", "docs/wasm-demo/demo.noe", "Rich demo: records, recursion, floats, strings, lists, match"},
	{"selfcheck", "bootstrap/noether_selfcheck.noe", "Bootstrap self-check: fib(10) (theorems are kernel-verified, not compiled)"},
}

func nodeWasmRunner(t *testing.T) string {
	t.Helper()
	if _, err := exec.LookPath("node"); err != nil {
		return ""
	}
	out, err := exec.Command("go", "env", "GOROOT").Output()
	if err != nil {
		return ""
	}
	p := filepath.Join(strings.TrimSpace(string(out)), "lib", "wasm", "go_js_wasm_exec")
	if _, err := os.Stat(p); err != nil {
		return ""
	}
	return p
}

// TestWasmDemo verifies (and, with UPDATE_WASM_DEMO=1, regenerates) docs/wasm-demo:
//
//	UPDATE_WASM_DEMO=1 CGO_ENABLED=0 go test ./internal/codegen -run TestWasmDemo
func TestWasmDemo(t *testing.T) {
	root := repoRoot(t)
	demoDir := filepath.Join(root, "docs", "wasm-demo")
	update := os.Getenv("UPDATE_WASM_DEMO") == "1"
	runner := nodeWasmRunner(t)
	man := demoManifest{
		Status:   "CHECKED",
		Note:     "Compiled by internal/codegen; equivalence to the interpreter is evidenced by differential execution only. Never PROVED.",
		Programs: map[string]demoProgram{},
	}
	var old demoManifest
	if b, err := os.ReadFile(filepath.Join(demoDir, "manifest.json")); err == nil {
		_ = json.Unmarshal(b, &old)
	}
	for _, p := range demoPrograms {
		res, err := EmitGo(filepath.Join(root, p.src))
		if err != nil {
			t.Fatalf("%s: %v", p.name, err)
		}
		so, se, code := runGo(t, res.GoSource)
		if code != 0 || se != "" {
			t.Fatalf("%s: native run exit=%d stderr=%q", p.name, code, se)
		}
		if ref, ok := interp(t, mustRead(t, filepath.Join(root, p.src))); ok && ref != so {
			t.Fatalf("%s: native output diverges from interpreter:\n%q\n%q", p.name, so, ref)
		}
		genPath := filepath.Join(demoDir, p.name+".gen.go")
		wasmPath := filepath.Join(demoDir, p.name+".wasm")
		if update {
			if err := os.WriteFile(genPath, []byte("//go:build ignore\n\n"+res.GoSource), 0o644); err != nil {
				t.Fatal(err)
			}
			if err := BuildWASM(res.GoSource, wasmPath); err != nil {
				t.Fatalf("%s: %v", p.name, err)
			}
		}
		gen, err := os.ReadFile(genPath)
		if err != nil || string(gen) != "//go:build ignore\n\n"+res.GoSource {
			t.Fatalf("%s.gen.go is stale; regenerate with UPDATE_WASM_DEMO=1 (err=%v)", p.name, err)
		}
		wasm, err := os.ReadFile(wasmPath)
		if err != nil || len(wasm) < 8 || string(wasm[:4]) != "\x00asm" {
			t.Fatalf("%s.wasm missing or not a WebAssembly module (err=%v)", p.name, err)
		}
		if runner != "" {
			cmd := exec.Command(runner, wasmPath)
			var wo, we bytes.Buffer
			cmd.Stdout, cmd.Stderr = &wo, &we
			if err := cmd.Run(); err != nil || wo.String() != so {
				t.Fatalf("%s.wasm under node: err=%v stdout=%q stderr=%q, want %q", p.name, err, wo.String(), we.String(), so)
			}
		}
		man.Programs[p.name] = demoProgram{
			Source: filepath.Base(p.src), Title: p.title,
			SourceSHA256: res.SourceSHA256, GoSHA256: res.GoSHA256, WasmSHA256: sha256Hex(wasm), Stdout: so,
		}
	}
	if update {
		b, _ := json.MarshalIndent(man, "", "  ")
		if err := os.WriteFile(filepath.Join(demoDir, "manifest.json"), append(b, '\n'), 0o644); err != nil {
			t.Fatal(err)
		}
		// wasm_exec.js must match the toolchain that built the .wasm files.
		if out, err := exec.Command("go", "env", "GOROOT").Output(); err == nil {
			if js, err := os.ReadFile(filepath.Join(strings.TrimSpace(string(out)), "lib", "wasm", "wasm_exec.js")); err == nil {
				_ = os.WriteFile(filepath.Join(demoDir, "wasm_exec.js"), js, 0o644)
			}
		}
		return
	}
	// Verify mode: manifest digests must describe the files on disk and the current codegen output.
	if old.Status != "CHECKED" {
		t.Fatalf("manifest status = %q, want CHECKED", old.Status)
	}
	for name, got := range man.Programs {
		want, ok := old.Programs[name]
		if !ok {
			t.Fatalf("manifest.json lacks %s", name)
		}
		if want.SourceSHA256 != got.SourceSHA256 || want.GoSHA256 != got.GoSHA256 || want.WasmSHA256 != got.WasmSHA256 || want.Stdout != got.Stdout {
			t.Fatalf("manifest.json is stale for %s; regenerate with UPDATE_WASM_DEMO=1", name)
		}
	}
	// wasm_exec.js must be the one shipped with this Go toolchain.
	if out, err := exec.Command("go", "env", "GOROOT").Output(); err == nil {
		if want, err := os.ReadFile(filepath.Join(strings.TrimSpace(string(out)), "lib", "wasm", "wasm_exec.js")); err == nil {
			got, _ := os.ReadFile(filepath.Join(demoDir, "wasm_exec.js"))
			if !bytes.Equal(got, want) {
				t.Fatalf("docs/wasm-demo/wasm_exec.js does not match this Go toolchain; regenerate with UPDATE_WASM_DEMO=1")
			}
		}
	}
}

func mustRead(t *testing.T, p string) string {
	t.Helper()
	b, err := os.ReadFile(p)
	if err != nil {
		t.Fatal(err)
	}
	return string(b)
}
