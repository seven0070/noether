package types

import (
	"math/big"
	"os"
	"path/filepath"
	"testing"

	"noether/internal/kernel"
	"noether/internal/loader"
	"noether/internal/parser"
	"noether/internal/smt"
)

func TestV2BuiltinsAllRegistered(t *testing.T) {
	required := []string{
		// §2 Parallel
		"par_map", "par_filter", "par_reduce", "par_range",
		// §3 Complex & IV
		"complex", "complex_iv", "complex_f64",
		"c_re", "c_im", "c_conj", "c_abs2", "c_abs", "c_arg", "c_exp", "c_sqrt",
		"iv_atan", "iv_atan2", "iv_tanh",
		// §4 Tensor & FFT
		"tensor", "zeros", "ones", "eye", "reshape", "transpose",
		"matmul", "dot", "einsum", "t_norm", "t_sum", "t_mean",
		"fft1d", "ifft1d", "fft2d", "ifft2d",
		// §5 RevAD
		"rev_grad", "rev_jacobian", "rev_hessian",
		// §6 Gröbner & LinAlg
		"grobner", "ideal_mem", "nullstellensatz",
		"mat_det", "mat_rref", "mat_inv", "mat_nullspace", "mat_solve", "mat_charpoly", "krawczyk_solve",
		// §7 Combinatorics, SMT, ODE, BMC
		"schur_cnf", "smt_solve", "ode_enclose", "bmc_check", "synthesize",
		// §8 Quantum & PDE
		"pauli_x", "pauli_y", "pauli_z", "kron",
		"is_hermitian", "is_unitary", "commutator", "expect", "heisenberg_check",
		"schrodinger_split_step", "schrodinger_cn",
		"pde_heat_1d", "pde_wave_1d", "pde_burgers_1d", "navier_stokes_2d",
		"qubit_model", "qubit_apply", "bioelectric_model",
		// §9 Plot
		"plot_svg", "plot_curve_svg", "plot_heatmap_svg",
	}
	for _, name := range required {
		if _, ok := BuiltinSigs[name]; !ok {
			t.Errorf("missing v2 builtin registration: %q", name)
		}
	}
}

func TestV2ParMutableCaptureRejected(t *testing.T) {
	badCases := []struct {
		name string
		src  string
	}{
		{
			name: "par_map_write_outer_mut",
			src: `
let mut acc = 0
let out = par_map([1, 2, 3], |x: Int| {
    acc = acc + x
    x
})
`,
		},
		{
			name: "par_map_read_outer_mut",
			src: `
let mut scale = 2
let out = par_map([1, 2, 3], |x: Int| x * scale)
`,
		},
		{
			name: "par_filter_capture_mut",
			src: `
let mut thresh = 5
let out = par_filter([1, 6, 8], |x: Int| x > thresh)
`,
		},
		{
			name: "par_reduce_capture_mut",
			src: `
let mut bias = 1
let out = par_reduce([1, 2, 3], 0, |a: Int, b: Int| a + b + bias)
`,
		},
		{
			name: "par_range_capture_mut",
			src: `
let mut total = 0
let out = par_range(0, 4, |i: Int| {
    total = total + i
    i
})
`,
		},
		{
			name: "par_map_named_closure_captures_mut",
			src: `
let mut k = 3
let f = |x: Int| x + k
let out = par_map([1, 2], f)
`,
		},
		{
			name: "par_map_named_fn_mutates_mut",
			src: `
let mut k = 0
fn bump(x: Int) -> Int {
    k = k + x
    k
}
let out = par_map([1, 2], bump)
`,
		},
	}

	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			_, bag := checkSource(t, tc.src, Options{})
			if _, ok := hasDiagCode(bag, "E_PAR_MUTABLE_CAPTURE"); !ok {
				t.Fatalf("expected E_PAR_MUTABLE_CAPTURE, got: %v", bag.Items)
			}
		})
	}

	// Valid cases: immutable capture and local let mut inside lambda.
	goodCases := []string{
		`let k = 10
let out = par_map([1, 2, 3], |x: Int| x + k)`,
		`let out = par_map([1, 2, 3], |x: Int| {
    let mut tmp = x
    tmp = tmp * 2
    tmp
})`,
		`let out = par_reduce([1, 2, 3, 4], 0, |a: Int, b: Int| a + b, 2)`,
	}
	for i, src := range goodCases {
		_, bag := checkSource(t, src, Options{})
		if bag.HasErrors() {
			t.Fatalf("good case %d unexpectedly failed: %v", i, bag.Items)
		}
	}
}

func TestV2ComplexStrictnessAndDims(t *testing.T) {
	// Valid exact, interval, float, and dimensionless ops.
	good := `
let zr: Complex[Rat] = complex(1, 2)
let za: Complex = zr
let zi: Complex[Interval] = complex_iv(1, 2)
let zi2: Complex[Interval] = zr
let zf: Complex[Float] = complex_f64(1.0f, 2.0f)
let re_r: Rat = c_re(zr)
let im_f: Float = c_im(zf)
let conj_r: Complex[Rat] = c_conj(zr)
let ab2: Rat = c_abs2(zr)
let ab: Interval = c_abs(zr)
let e_z: Complex[Float] = c_exp(zf)
let l1: Qty[Complex[Rat], L] = complex(1 [m], 2 [m])
let l2: Qty[Complex[Rat], L] = complex(3 [m], 4 [m])
let lsum = l1 + l2
`
	_, bag := checkSource(t, good, Options{})
	if bag.HasErrors() {
		t.Fatalf("valid Complex program failed: %v", bag.Items)
	}

	// Strict rejections: NO silent Float <-> Complex[Rat|Interval] coercions.
	badCases := []struct {
		name string
		src  string
		code string
	}{
		{"float_arg_to_complex", `let z = complex(1.0f, 2.0f)`, "E_PROMO_UNCERTIFIED"},
		{"float_arg_to_complex_iv", `let z = complex_iv(1.0f, 2)`, "E_PROMO_UNCERTIFIED"},
		{"complex_f64_to_complex_rat", `let z: Complex[Rat] = complex_f64(1.0f, 2.0f)`, "E_PROMO_UNCERTIFIED"},
		{"complex_f64_to_complex_iv", `let z: Complex[Interval] = complex_f64(1.0f, 2.0f)`, "E_PROMO_UNCERTIFIED"},
		{"complex_rat_add_complex_f64", `let z = complex(1, 2) + complex_f64(1.0f, 2.0f)`, "E_PROMO_UNCERTIFIED"},
		{"complex_rat_add_float", `let z = complex(1, 2) + 1.5f`, "E_PROMO_UNCERTIFIED"},
		{"complex_dim_mismatch_parts", `let z = complex(1 [m], 2 [s])`, "E_DIM_MISMATCH"},
		{"c_exp_dimensionful", `let z = c_exp(complex(1 [m], 0 [m]))`, "E_DIM_NOT_DIMENSIONLESS"},
		{"c_arg_dimensionful", `let a = c_arg(complex(1 [m], 1 [m]))`, "E_DIM_NOT_DIMENSIONLESS"},
		{"iv_atan_float", `let a = iv_atan(1.0f)`, "E_PROMO_UNCERTIFIED"},
		{"iv_tanh_float", `let a = iv_tanh(1.0f)`, "E_PROMO_UNCERTIFIED"},
		{"iv_atan2_dim_mismatch", `let a = iv_atan2(1 [m], 1 [s])`, "E_DIM_MISMATCH"},
	}
	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			_, bag := checkSource(t, tc.src, Options{})
			if _, ok := hasDiagCode(bag, tc.code); !ok {
				t.Fatalf("expected %s, got: %v", tc.code, bag.Items)
			}
		})
	}
}

func TestV2TensorShapesDimsFFTAndPDE(t *testing.T) {
	good := `
let a = zeros([2, 3])
let b = ones([3, 4])
let c = matmul(a, b)
let d = zeros([2, 4])
let e = c + d
let id = eye(3)
let r = reshape(a, [6])
let tr = transpose(a)
let m = matmul(a, tr)
let f = fft1d([1.0f, 0.0f, -1.0f, 0.0f])
let t1 = tensor([1.0f [m], 2.0f [m]])
let t2 = tensor([3.0f [m], 4.0f [m]])
let ts = t1 + t2
`
	_, bag := checkSource(t, good, Options{})
	if bag.HasErrors() {
		t.Fatalf("valid Tensor/FFT program failed: %v", bag.Items)
	}

	badCases := []struct {
		name string
		src  string
		code string
	}{
		{"matmul_mismatch", `let c = matmul(zeros([2, 3]), zeros([4, 5]))`, "E_SHAPE_MISMATCH"},
		{"tensor_add_mismatch", `let c = zeros([2, 3]) + zeros([2, 4])`, "E_SHAPE_MISMATCH"},
		{"reshape_count_mismatch", `let c = reshape(zeros([2, 3]), [4, 4])`, "E_SHAPE_MISMATCH"},
		{"tensor_data_shape_mismatch", `let c = tensor([1.0f, 2.0f, 3.0f], [2, 2])`, "E_SHAPE_MISMATCH"},
		{"dot_mismatch", `let c = dot(zeros([3]), zeros([4]))`, "E_SHAPE_MISMATCH"},
		{"tensor_dim_mismatch", `let c = tensor([1.0f [m], 2.0f [m]]) + tensor([1.0f [s], 2.0f [s]])`, "E_DIM_MISMATCH"},
		{"fft1d_non_pow2", `let f = fft1d([1.0f, 2.0f, 3.0f])`, "E_FFT_SIZE"},
		{"fft2d_non_pow2", `let f = fft2d([1.0f, 2.0f, 3.0f, 4.0f, 5.0f, 6.0f], 2, 3)`, "E_FFT_SIZE"},
		{"pde_heat_cfl", `let r = pde_heat_1d(#{ alpha: 1.0f, dt: 0.1f, dx: 0.1f })`, "E_CFL_VIOLATION"},
		{"pde_wave_cfl", `let r = pde_wave_1d(#{ c: 2.0f, dt: 0.1f, dx: 0.1f })`, "E_CFL_VIOLATION"},
		{"ns2d_diff_cfl", `let r = navier_stokes_2d(#{ nu: 1.0f, dt: 0.1f, n: 16, scheme: "rk4" })`, "E_CFL_VIOLATION"},
	}
	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			_, bag := checkSource(t, tc.src, Options{})
			if _, ok := hasDiagCode(bag, tc.code); !ok {
				t.Fatalf("expected %s, got: %v", tc.code, bag.Items)
			}
		})
	}
}

func TestV2FailFixtures11To13(t *testing.T) {
	cases := []struct {
		file string
		code string
	}{
		{"11_par_map_mutable_capture.noe", "E_PAR_MUTABLE_CAPTURE"},
		{"12_tensor_shape_dim_mismatch.noe", "E_SHAPE_MISMATCH"},
		{"13_pde_cfl_violation.noe", "E_CFL_VIOLATION"},
	}
	for _, tc := range cases {
		t.Run(tc.file, func(t *testing.T) {
			path := filepath.Join("..", "..", "testdata", "fail", tc.file)
			data, err := os.ReadFile(path)
			if err != nil {
				t.Fatalf("read %s: %v", path, err)
			}
			src := string(data)
			file, parseBag := parser.Parse(path, src)
			if parseBag.HasErrors() {
				t.Fatalf("parse %s: %s", path, parseBag.Render(map[string]string{path: src}))
			}
			g := &loader.Graph{
				Entry:   path,
				Order:   []string{path},
				Modules: map[string]*loader.Module{path: {Path: path, File: file, Source: src}},
				Sources: map[string]string{path: src},
			}
			_, bag := CheckProgram(g, Options{})
			if _, ok := hasDiagCode(bag, tc.code); !ok {
				t.Fatalf("%s: expected %s, got: %v", tc.file, tc.code, bag.Items)
			}
		})
	}
}

func TestV2VerifiedBsearchObligations(t *testing.T) {
	path := filepath.Join("..", "..", "examples", "07_verified_bsearch.noe")
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("read %s: %v", path, err)
	}
	src := string(data)
	file, parseBag := parser.Parse(path, src)
	if parseBag.HasErrors() {
		t.Fatalf("parse errors:\n%s", parseBag.Render(map[string]string{path: src}))
	}
	g := &loader.Graph{
		Entry:   path,
		Order:   []string{path},
		Modules: map[string]*loader.Module{path: {Path: path, File: file, Source: src}},
		Sources: map[string]string{path: src},
	}
	prog, bag := CheckProgram(g, Options{})
	if bag.HasErrors() {
		t.Fatalf("unexpected errors in 07_verified_bsearch.noe:\n%s", bag.Render(map[string]string{path: src}))
	}

	// Verify EVERY single obligation against the isolated kernel and inspect VC statuses.
	var sawInvEntry, sawInvInductive, sawDecNonNeg, sawDecStep, sawMidBounds, sawSortedChecked bool
	provedCount, checkedCount := 0, 0
	for i := range prog.Obligations {
		ob := &prog.Obligations[i]
		if err := kernel.VerifyObligation(ob); err != nil {
			t.Fatalf("kernel rejected obligation %s (%s): %v", ob.ID, ob.Goal, err)
		}
		t.Logf("  %s [%-7s] rule=%-13s goal=%s", ob.ID, ob.Status, ob.Rule, ob.Goal)
		switch ob.Status {
		case kernel.StatusProved:
			provedCount++
		case kernel.StatusChecked:
			checkedCount++
		default:
			t.Fatalf("unexpected status %s for %s (%s)", ob.Status, ob.ID, ob.Goal)
		}
		switch {
		case ob.Goal == "(((lo >= 0) && (hi <= len(a))) && (lo <= hi))" && ob.Status == kernel.StatusProved:
			sawInvEntry = true
		case ob.Status == kernel.StatusProved && len(ob.Goal) >= 9 && ob.Goal[:9] == "inductive":
			sawInvInductive = true
		case ob.Status == kernel.StatusProved && len(ob.Goal) >= 18 && ob.Goal[:18] == "decreases non-neg:":
			sawDecNonNeg = true
		case ob.Status == kernel.StatusProved && len(ob.Goal) >= 14 && ob.Goal[:14] == "decreases step":
			sawDecStep = true
		case ob.Goal == "0 <= mid && mid < len(a)" && ob.Status == kernel.StatusProved:
			sawMidBounds = true
		case ob.Goal == "sorted(a)" && ob.Status == kernel.StatusChecked:
			sawSortedChecked = true
		}
	}
	t.Logf("07_verified_bsearch.noe summary: PROVED=%d CHECKED=%d", provedCount, checkedCount)
	if !sawInvEntry || !sawInvInductive || !sawDecNonNeg || !sawDecStep || !sawMidBounds {
		t.Fatalf("missing required PROVED bsearch VC: entry=%v ind=%v decNN=%v decStep=%v mid=%v",
			sawInvEntry, sawInvInductive, sawDecNonNeg, sawDecStep, sawMidBounds)
	}
	if !sawSortedChecked {
		t.Fatalf("expected sorted(a) call-site precondition to remain honestly CHECKED")
	}

	// Also confirm literal list OOB accesses are still REFUTED.
	for _, oobSrc := range []string{
		`let xs = [1, 2, 3]
let v = xs[5]`,
		`let xs = [1, 2, 3]
let v = xs[-1]`,
	} {
		_, obag := checkSource(t, oobSrc, Options{})
		if _, ok := hasDiagCode(obag, "E_VC_REFUTED"); !ok {
			t.Fatalf("expected E_VC_REFUTED for OOB literal index:\n%s\ngot: %v", oobSrc, obag.Items)
		}
	}
}

func TestV2SortedArraySMTEmatching(t *testing.T) {
	// sorted(a) && lo <= mid && mid < hi && a[mid] > target => a[hi-1] > target
	// Negate goal: a[hi-1] <= target => UNSAT via ground sorted(a) E-matching!
	res := ProveSortedArrayQuery(
		"a",
		[]string{"lo", "mid", "hi", "target"},
		[]smt.LinearExpr{
			{"mid": big.NewRat(1, 1)},
			{"hi": big.NewRat(1, 1)},
		},
		func(s *smt.Solver, arr smt.TermID, selVars []string) {
			aMid := selVars[0]
			aHi := selVars[1]
			// mid <= hi
			s.AddClause(s.Arith(smt.LinearConstraint{
				Coeffs: smt.LinearExpr{"mid": big.NewRat(1, 1), "hi": big.NewRat(-1, 1)},
				Op:     smt.OpLE,
				RHS:    big.NewRat(0, 1),
			}))
			// a[mid] > target
			s.AddClause(s.Arith(smt.LinearConstraint{
				Coeffs: smt.LinearExpr{aMid: big.NewRat(1, 1), "target": big.NewRat(-1, 1)},
				Op:     smt.OpGT,
				RHS:    big.NewRat(0, 1),
			}))
			// Negated goal: a[hi] <= target
			s.AddClause(s.Arith(smt.LinearConstraint{
				Coeffs: smt.LinearExpr{aHi: big.NewRat(1, 1), "target": big.NewRat(-1, 1)},
				Op:     smt.OpLE,
				RHS:    big.NewRat(0, 1),
			}))
		},
	)
	if res.Status != smt.UNSAT {
		t.Fatalf("expected UNSAT from sorted(a) E-matching, got %s", res.Status)
	}
}

func TestV2ParIndirectMutableCaptureRejected(t *testing.T) {
	badCases := []struct {
		name string
		src  string
	}{
		{
			name: "via_returned_closure_lambda",
			src: `
fn make_inc() -> fn() -> Int {
  let mut x: Int = 0
  || { x = x + 1; x }
}
let inc = make_inc()
par_map([1, 2, 3], |i: Int| inc() + i, 2)
`,
		},
		{
			name: "via_returned_closure_direct",
			src: `
fn make_inc() -> fn(Int) -> Int {
  let mut x: Int = 0
  |i: Int| { x = x + i; x }
}
par_map([1, 2, 3], make_inc(), 2)
`,
		},
		{
			name: "via_closure_in_list",
			src: `
fn run() -> List[Int] {
  let mut x: Int = 0
  let inc = || { x = x + 1; x }
  let fns = [inc]
  par_map([1, 2, 3], |i: Int| (fns[0])() + i, 2)
}
run()
`,
		},
		{
			name: "via_closure_in_list_direct",
			src: `
fn run() -> List[Int] {
  let mut x: Int = 0
  let inc = |i: Int| { x = x + i; x }
  let fns = [inc]
  par_map([1, 2, 3], fns[0], 2)
}
run()
`,
		},
		{
			name: "via_closure_in_tuple",
			src: `
fn run() -> List[Int] {
  let mut x: Int = 0
  let inc = || { x = x + 1; x }
  let pair = (inc, 1)
  par_map([1, 2, 3], |i: Int| (pair[0])() + i, 2)
}
run()
`,
		},
		{
			name: "via_closure_in_record",
			src: `
fn run() -> List[Int] {
  let mut x: Int = 0
  let inc = || { x = x + 1; x }
  let box = #{ f: inc }
  par_map([1, 2, 3], |i: Int| (box.f)() + i, 2)
}
run()
`,
		},
	}

	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			_, bag := checkSource(t, tc.src, Options{})
			if _, ok := hasDiagCode(bag, "E_PAR_MUTABLE_CAPTURE"); !ok {
				t.Fatalf("expected E_PAR_MUTABLE_CAPTURE, got: %v", bag.Items)
			}
		})
	}

	// Fresh factory call inside the worker creates a fresh closure per item and must stay allowed.
	good := `
fn make_inc() -> fn() -> Int {
  let mut x: Int = 0
  || { x = x + 1; x }
}
let out = par_map([1, 2, 3], |i: Int| (make_inc())() + i, 2)
`
	if _, bag := checkSource(t, good, Options{}); bag.HasErrors() {
		t.Fatalf("expected fresh factory call inside worker to pass, got: %v", bag.Items)
	}
}
