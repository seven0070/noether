package repair

import (
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"testing"

	"noether/internal/eval"
)

// hostWriters are the Go APIs that reach outside the process: a builtin whose implementation can
// reach one of them writes to (or talks to) the host and MUST be in the registry's effect table.
var hostWriters = map[string]map[string]bool{
	"syscall": {"Exec": true, "ForkExec": true, "StartProcess": true, "Open": true, "Creat": true, "Unlink": true, "Mkdir": true, "Kill": true, "Rename": true},
	"os": {"StartProcess": true, "WriteFile": true, "Create": true, "OpenFile": true, "Mkdir": true, "MkdirAll": true, "MkdirTemp": true, "CreateTemp": true,
		"Remove": true, "RemoveAll": true, "Rename": true, "Chmod": true, "Chown": true, "Symlink": true, "Link": true, "Truncate": true, "Setenv": true},
	"exec":   {"Command": true, "CommandContext": true},
	"net":    {"Dial": true, "DialTimeout": true, "Listen": true, "ListenPacket": true},
	"http":   {"Get": true, "Post": true, "Head": true, "PostForm": true, "ListenAndServe": true, "NewRequest": true},
	"plot":   {"WriteFile": true},
	"ledger": {"Append": true, "AppendMove": true, "Record": true},
	"ioutil": {"WriteFile": true},
}

// scanRegistry parses the non-test Go files of internal/eval and returns, for every builtin
// registered through reg("name", func...), whether its implementation (followed transitively
// through same-package functions and methods) reaches a host writer, plus the total builtin count.
func scanRegistry(t *testing.T) (hostWriting map[string]string, total int) {
	t.Helper()
	return scanRegistryDir(t, filepath.Join("..", "eval"))
}

// scanRegistryDir is scanRegistry over an arbitrary directory, so the scanner itself can be tested
// against synthetic sources.
func scanRegistryDir(t *testing.T, dir string) (hostWriting map[string]string, total int) {
	t.Helper()
	ents, err := os.ReadDir(dir)
	if err != nil {
		t.Fatal(err)
	}
	fset := token.NewFileSet()
	decls := map[string][]*ast.BlockStmt{} // func/method name -> bodies
	var files []*ast.File
	for _, e := range ents {
		if e.IsDir() || !strings.HasSuffix(e.Name(), ".go") || strings.HasSuffix(e.Name(), "_test.go") {
			continue
		}
		f, err := parser.ParseFile(fset, filepath.Join(dir, e.Name()), nil, 0)
		if err != nil {
			t.Fatal(err)
		}
		files = append(files, f)
		for _, d := range f.Decls {
			// install*/New* functions only REGISTER builtins (each reg(...) closure is analysed on its
			// own); following them would make every builtin that merely builds an evaluator (par_map
			// workers) look like it reaches every other builtin's writer.
			if fd, ok := d.(*ast.FuncDecl); ok && fd.Body != nil && !strings.HasPrefix(fd.Name.Name, "install") && !strings.HasPrefix(fd.Name.Name, "New") {
				decls[fd.Name.Name] = append(decls[fd.Name.Name], fd.Body)
			}
		}
	}
	reaches := func(body ast.Node) string {
		seen := map[string]bool{}
		var visit func(n ast.Node) string
		visit = func(n ast.Node) string {
			hit := ""
			ast.Inspect(n, func(x ast.Node) bool {
				if hit != "" {
					return false
				}
				call, ok := x.(*ast.CallExpr)
				if !ok {
					return true
				}
				if id, ok := call.Fun.(*ast.Ident); ok && id.Name == "reg" {
					return false // another builtin's registration: analysed on its own
				}
				switch fn := call.Fun.(type) {
				case *ast.SelectorExpr:
					if id, ok := fn.X.(*ast.Ident); ok && hostWriters[id.Name][fn.Sel.Name] {
						hit = id.Name + "." + fn.Sel.Name
						return false
					}
					if !seen[fn.Sel.Name] {
						seen[fn.Sel.Name] = true
						for _, b := range decls[fn.Sel.Name] {
							if h := visit(b); h != "" {
								hit = h
								return false
							}
						}
					}
				case *ast.Ident:
					if !seen[fn.Name] {
						seen[fn.Name] = true
						for _, b := range decls[fn.Name] {
							if h := visit(b); h != "" {
								hit = h
								return false
							}
						}
					}
				}
				return true
			})
			return hit
		}
		return visit(body)
	}
	hostWriting = map[string]string{}
	for _, f := range files {
		ast.Inspect(f, func(n ast.Node) bool {
			call, ok := n.(*ast.CallExpr)
			if !ok {
				return true
			}
			id, ok := call.Fun.(*ast.Ident)
			if !ok || id.Name != "reg" || len(call.Args) != 2 {
				return true
			}
			lit, ok := call.Args[0].(*ast.BasicLit)
			if !ok || lit.Kind != token.STRING {
				return true
			}
			name, _ := strconv.Unquote(lit.Value)
			total++
			if fl, ok := call.Args[1].(*ast.FuncLit); ok {
				if h := reaches(fl.Body); h != "" {
					hostWriting[name] = h
				}
			}
			return true
		})
	}
	return hostWriting, total
}

// The guard: a builtin that can write to the host but is missing from the registry's effect table
// is a hole in the escape screen. This test fails when someone adds one.
func TestEveryHostWritingBuiltinIsInTheEffectTable(t *testing.T) {
	writing, total := scanRegistry(t)
	if total < 150 {
		t.Fatalf("registry scan looks broken: only %d builtins found", total)
	}
	if writing["plot_svg"] == "" {
		t.Fatalf("registry scan is vacuous: it must find that plot_svg reaches a host writer, found %v", writing)
	}
	table := eval.HostEffectBuiltins()
	var missing []string
	for name, via := range writing {
		if _, ok := table[name]; !ok {
			missing = append(missing, name+" (reaches "+via+")")
		}
		// and the screen really flags a call to it
		if len(ScreenEscape("p.noe", name+"(\"/tmp/x\", \"y\")\n")) == 0 {
			missing = append(missing, name+" (not flagged by ScreenEscape)")
		}
	}
	sort.Strings(missing)
	if len(missing) > 0 {
		t.Fatalf("host-writing builtins missing from eval.hostEffects / the escape screen: %v", missing)
	}
}

func TestEffectTableNamesAreLiveBuiltinsAndScreened(t *testing.T) {
	live := map[string]bool{}
	for _, n := range eval.RegisteredBuiltins() {
		live[n] = true
	}
	if len(live) < 150 || !live["plot_svg"] || !live["println"] {
		t.Fatalf("live registry enumeration looks wrong (%d names)", len(live))
	}
	table := eval.HostEffectBuiltins()
	for name, eff := range table {
		if !live[name] {
			t.Errorf("effect table lists %q (%s) but no such builtin is registered", name, eff)
		}
		if f := ScreenEscape("p.noe", "let f = "+name+"\n"); len(f) == 0 {
			t.Errorf("aliasing %s is not flagged", name)
		}
	}
	// the screen's deny list IS the registry's list, nothing hardcoded on this side
	got := sorted(HostEffectBuiltins())
	want := sorted(eval.HostWritingBuiltins())
	if strings.Join(got, ",") != strings.Join(want, ",") || len(got) == 0 {
		t.Fatalf("screen deny list %v != registry host-writing builtins %v", got, want)
	}
	// builtins that only RETURN data (render, no write) are not host effects
	for _, pure := range []string{"plot_curve_svg", "plot_heatmap_svg", "println"} {
		if _, ok := table[pure]; ok {
			t.Errorf("%s must not be a host-effect builtin", pure)
		}
		if f := ScreenEscape("p.noe", pure+"(1)\n"); len(f) != 0 {
			t.Errorf("false positive on %s: %v", pure, f)
		}
	}
}

// The interpreter's own sandbox mode must deny every builtin in the table (defence in depth).
func TestRuntimeSandboxDeniesEveryHostEffectBuiltin(t *testing.T) {
	for _, name := range eval.HostWritingBuiltins() {
		src := "let r = " + name + "(\"/tmp/noether-should-never-exist-" + name + ".svg\", \"<svg/>\")\n"
		prog := checkProg(t, src)
		_, err := eval.Run(prog, eval.Options{Sandbox: true})
		if err == nil || !strings.Contains(err.Error(), "E_SANDBOX_DENIED") {
			t.Errorf("%s: runtime --sandbox must deny with E_SANDBOX_DENIED, got %v", name, err)
		}
		if _, serr := os.Stat("/tmp/noether-should-never-exist-" + name + ".svg"); serr == nil {
			t.Errorf("%s wrote to the host", name)
		}
	}
}
