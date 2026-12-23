package codegen

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestExtendedFeaturesNativeAndWasm(t *testing.T) {
	cases := []struct {
		name string
		src  string
		want string
	}{
		{name: "adt_match", src: "type Shape = Circle(Rat) | Rect(Rat, Rat) | Point\nfn area(s: Shape) -> Rat {\n  match s {\n    Circle(r) => 3 * r * r,\n    Rect(w, h) => w * h,\n    Point => 0,\n  }\n}\nprintln(area(Circle(2)), area(Rect(3, 4)), area(Point))\n", want: "12 12 0\n"},
		{name: "closures_hof", src: "fn make_adder(k: Int) -> fn(Int) -> Int { |x: Int| x + k }\nlet add5 = make_adder(5)\nlet xs = [1, 2, 3, 4]\nlet ys = map(filter(xs, |x: Int| x % 2 == 0), |x: Int| add5(x))\nprintln(fold(ys, 0, |a: Int, b: Int| a + b))\n", want: "16\n"},
		{name: "tuples_and_maps", src: "let p = (10, \"hi\", true)\nmatch p {\n  (a, b, c) => println(a, b, c),\n}\nlet m = #{ x: 42, y: 7 }\nprintln(m[\"x\"], m.y, len(m))\n", want: "10 hi true\n42 7 2\n"},
		{name: "untyped_params_and_ilog2", src: "fn double(x) { x + x }\nprintln(double(21), double(1.5f), ilog2(16), ilog2(1))\n", want: "42 3 4 0\n"},
		{name: "bigint_arithmetic", src: "let a = 12345678901234567891\nlet m89 = 2^89 - 1\nprintln(a % 1000000007, m89)\n", want: "814816193 618970019642690137449562111\n"},
	}
	dir := t.TempDir()
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			res, err := EmitGoSource(tc.name+".noe", tc.src)
			if err != nil {
				t.Fatalf("EmitGoSource failed: %v", err)
			}
			bin := filepath.Join(dir, tc.name)
			if err := BuildGoBinary(res.GoSource, bin); err != nil {
				t.Fatalf("BuildGoBinary failed: %v", err)
			}
			out, err := exec.Command(bin).CombinedOutput()
			if err != nil {
				t.Fatalf("exec failed: %v (%s)", err, string(out))
			}
			if string(out) != tc.want {
				t.Fatalf("stdout = %q, want %q", string(out), tc.want)
			}
		})
	}
}

func TestRepoNewlySupportedCompileToWASM(t *testing.T) {
	if testing.Short() {
		t.Skip("WASM build skipped in -short mode")
	}
	root := filepath.Join("..", "..")
	files := []string{
		"testdata/pass/01_exact_and_units.noe",
		"testdata/pass/02_closures_and_tco.noe",
		"examples/01_collatz_sieve.noe",
		"examples/02_sos_and_quintic_root.noe",
		"examples/03_prime_cert_gaps.noe",
		"examples/04_kepler_symplectic.noe",
		"examples/05_noether_buckingham.noe",
		"examples/06_ramsey_r33_rup.noe",
		"examples/08_grobner_geometry_proof.noe",
		"examples/09_ramsey_r34_schur_parallel.noe",
		"examples/14_ai_conjecture_verify_loop.noe",
	}
	dir := t.TempDir()
	for _, rel := range files {
		t.Run(filepath.Base(rel), func(t *testing.T) {
			res, err := EmitGo(filepath.Join(root, rel))
			if err != nil {
				t.Fatalf("EmitGo(%s): %v", rel, err)
			}
			wasmOut := filepath.Join(dir, strings.TrimSuffix(filepath.Base(rel), ".noe")+".wasm")
			if err := BuildWASM(res.GoSource, wasmOut); err != nil {
				t.Fatalf("BuildWASM(%s): %v", rel, err)
			}
			st, err := os.Stat(wasmOut)
			if err != nil || st.Size() == 0 {
				t.Fatalf("empty wasm artifact for %s", rel)
			}
		})
	}
}
