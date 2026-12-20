package eval

import (
	"encoding/json"
	"math"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/diag"
	"noether/internal/kernel"
	"noether/internal/loader"
	"noether/internal/parser"
	"noether/internal/sat/rup"
	"noether/internal/smt"
	"noether/internal/types"
	"noether/internal/value"
)

func evalV2Snippet(t *testing.T, src string) (*Evaluator, value.Value, string, error) {
	t.Helper()
	f, bag := parser.Parse("v2_test.noe", src)
	if bag.HasErrors() {
		t.Fatalf("parse errors: %v", bag.Items)
	}
	var out strings.Builder
	ev := NewEvaluator(Options{
		Stdout: func(s string) { out.WriteString(s) },
	})
	val, err := ev.ExecFile(f, ev.Global, false)
	return ev, val, out.String(), err
}

func TestV2ParDeterminismAndRace(t *testing.T) {
	src := `
let xs = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
let mapped = par_map(xs, |x| x * x, 4)
assert_eq(mapped, [1, 4, 9, 16, 25, 36, 49, 64, 81, 100])
let evens = par_filter(xs, |x| x % 2 == 0, 4)
assert_eq(evens, [2, 4, 6, 8, 10])
let sum = par_reduce(xs, 0, |a, b| a + b, 4)
assert_eq(sum, 55)
let rng = par_range(0, 12, |i| i + 1, 4)
assert_eq(len(rng), 12)
assert_eq(rng[0], 1)
assert_eq(rng[11], 12)
println("par_ok", sum)
`
	ev, _, stdout, err := evalV2Snippet(t, src)
	if err != nil {
		t.Fatalf("par eval failed: %v", err)
	}
	if !strings.Contains(stdout, "par_ok 55") {
		t.Fatalf("unexpected stdout: %q", stdout)
	}
	if ev.Meter.Steps <= 0 {
		t.Fatalf("expected merged meter steps > 0")
	}
}

func TestV2ParMutableCaptureRejected(t *testing.T) {
	src := `
let mut acc = 0
par_map([1, 2, 3, 4], |x| {
  acc = acc + x
  x
}, 2)
`
	_, _, _, err := evalV2Snippet(t, src)
	if err == nil {
		t.Fatalf("expected E_PAR_MUTABLE_CAPTURE, got nil")
	}
	re, ok := err.(*diag.RuntimeError)
	if !ok || re.Diag.Code != "E_PAR_MUTABLE_CAPTURE" {
		t.Fatalf("expected E_PAR_MUTABLE_CAPTURE, got %v", err)
	}
}

func TestV2ComplexAndTensorAndFFT(t *testing.T) {
	src := `
let z1 = complex(3, 4)
let z2 = complex(1, -2)
let z3 = z1 + z2
assert_eq(c_re(z3), rat(4, 1))
assert_eq(c_im(z3), rat(2, 1))
assert_eq(c_abs2(z1), rat(25, 1))
let zc = c_conj(z1)
assert_eq(c_im(zc), rat(-4, 1))
let zf = complex_f64(1.0f, 2.0f)
let ze = c_exp(zf)
assert(c_abs(ze) > 0.0f)
let ziv = complex_iv(rat(1, 2), rat(1, 2))
let zs = c_sqrt(ziv)
assert(lo(c_re(zs)) > 0.0f)
let aiv = iv_atan(1)
assert(lo(aiv) > 0.0f)
let a2iv = iv_atan2(1, 1)
assert(lo(a2iv) > 0.0f)
let th = iv_tanh(1)
assert(lo(th) > 0.0f)

let m1 = tensor([1.0f, 2.0f, 3.0f, 4.0f], [2, 2])
let m2 = eye(2)
let m3 = matmul(m1, m2)
assert_eq(t_sum(m3), 10.0f)
assert_eq(t_mean(m3), 2.5f)
assert(t_norm(m3) > 5.0f)
let mt = transpose(m1)
let mr = reshape(mt, [4])
assert(dot(mr, ones([4])) == 10.0f)
let me = einsum("ij,jk->ik", m1, m2)
assert_eq(t_sum(me), 10.0f)
let zt = zeros([2, 3])
assert_eq(t_sum(zt), 0.0f)
let sig = [1.0f, 0.0f, 0.0f, 0.0f]
let freq = fft1d(sig)
let back = ifft1d(freq)
assert_eq(len(back), 4)
let f2 = fft2d(sig, 2, 2)
let b2 = ifft2d(f2, 2, 2)
assert_eq(len(b2), 4)
`
	_, _, _, err := evalV2Snippet(t, src)
	if err != nil {
		t.Fatalf("complex/tensor/fft failed: %v", err)
	}
}

func TestV2TensorShapeAndFFTSizes(t *testing.T) {
	_, _, _, err := evalV2Snippet(t, `matmul(zeros([2, 3]), zeros([4, 5]))`)
	if err == nil {
		t.Fatalf("expected E_SHAPE_MISMATCH")
	}
	re, ok := err.(*diag.RuntimeError)
	if !ok || re.Diag.Code != "E_SHAPE_MISMATCH" {
		t.Fatalf("expected E_SHAPE_MISMATCH, got %v", err)
	}

	_, _, _, err = evalV2Snippet(t, `fft1d([1.0f, 2.0f, 3.0f])`)
	if err == nil {
		t.Fatalf("expected E_FFT_SIZE")
	}
	re, ok = err.(*diag.RuntimeError)
	if !ok || re.Diag.Code != "E_FFT_SIZE" {
		t.Fatalf("expected E_FFT_SIZE, got %v", err)
	}
}

func TestV2RevAD(t *testing.T) {
	src := `
fn f(xs) {
  let x = xs[0]
  let y = xs[1]
  return x * x * y + sin(x) + exp(y * 0.0f) + sqrt(x * x + 1.0f) + tanh(y) + ln(x + 2.0f) + cos(y)
}
let g = rev_grad(f, [1.5f, 0.5f])
assert_eq(g.status, CHECKED)
assert_eq(len(g.grad), 2)

fn vec(xs) {
  let x = xs[0]
  let y = xs[1]
  return [x * y, x + y * y]
}
let j = rev_jacobian(vec, [2.0f, 3.0f])
assert_eq(j.status, CHECKED)
assert_eq(j.jacobian[0][0], 3.0f)
assert_eq(j.jacobian[0][1], 2.0f)

fn quad(xs) {
  return xs[0] * xs[0] + 3.0f * xs[0] * xs[1] + 2.0f * xs[1] * xs[1]
}
let h = rev_hessian(quad, [1.0f, 1.0f])
assert_eq(h.status, CHECKED)
assert(h.hessian[0][0] > 1.99f)
`
	_, _, _, err := evalV2Snippet(t, src)
	if err != nil {
		t.Fatalf("revad failed: %v", err)
	}
}

func TestV2GrobnerLinAlgAndAutoCert(t *testing.T) {
	src := `
sym x, y
let gb = grobner([x^2 - y, y - 1], [x, y], "grevlex")
assert(gb.count > 0)
let im = ideal_mem([x - y], [x, y], x^2 - y^2, "grevlex")
assert(im.member)
assert_eq(im.status, PROVED)
assert(verify_cert(im.cert))
let ns = nullstellensatz([x * y - 1, x], [x, y], "grevlex")
assert(ns.inconsistent)
assert_eq(ns.status, PROVED)
assert(verify_cert(ns.cert))

let A = [[rat(1,1), rat(1,2)], [rat(1,2), rat(1,3)]]
let d = mat_det(A)
assert_eq(d.status, PROVED)
assert_eq(d.det, rat(1, 12))
assert(verify_cert(d.cert))
let iv = mat_inv(A)
assert_eq(iv.status, PROVED)
assert(verify_cert(iv.cert))
let rr = mat_rref(A)
assert_eq(rr.rank, 2)
assert(verify_cert(rr.cert))
let sl = mat_solve(A, [rat(1,1), rat(1,1)])
assert_eq(sl.status, PROVED)
assert(verify_cert(sl.cert))
let cp = mat_charpoly(A)
assert_eq(cp.status, PROVED)
assert(verify_cert(cp.cert))
let nsA = mat_nullspace([[rat(1,1), rat(2,1)], [rat(2,1), rat(4,1)]])
assert_eq(nsA.nullity, 1)
assert(verify_cert(nsA.cert))
let Aiv = [[interval(rat(1,1), rat(1,1), 256), interval(rat(1,2), rat(1,2), 256)], [interval(rat(1,2), rat(1,2), 256), interval(rat(1,3), rat(1,3), 256)]]
let biv = [interval(rat(1,1), rat(1,1), 256), interval(rat(1,1), rat(1,1), 256)]
let kr = krawczyk_solve(Aiv, biv, 256)
assert(kr.unique)
assert_eq(kr.status, CERTIFIED)
assert(verify_cert(kr.cert))
`
	ev, _, _, err := evalV2Snippet(t, src)
	if err != nil {
		t.Fatalf("grobner/linalg failed: %v", err)
	}
	cert := FinalizeAutoCert(strings.Repeat("a", 64), ev.Obligations)
	if cert.Schema != kernel.SchemaV2 {
		t.Fatalf("expected cert/v2, got %s", cert.Schema)
	}
	if err := kernel.Verify(cert); err != nil {
		t.Fatalf("kernel.Verify(cert/v2) failed: %v", err)
	}

	// Verify v1 fallback when only v1 obligations exist.
	v1Cert := FinalizeAutoCert(strings.Repeat("a", 64), []kernel.Obligation{
		{ID: "o1", Status: kernel.StatusProved, Rule: kernel.RuleRefl, Goal: "x == x"},
	})
	if v1Cert.Schema != kernel.SchemaV1 {
		t.Fatalf("expected cert/v1 fallback, got %s", v1Cert.Schema)
	}
}

func TestV2SmtOdeBmcAndQuantumPde(t *testing.T) {
	tmpSVG := filepath.Join(t.TempDir(), "nested", "curve.svg")
	src := `
let sc = schur_cnf(13, 3)
assert_eq(sc.num_vars, 39)
let smt_sat = smt_solve(#{
  vars: ["x", "y"],
  int_vars: ["x", "y"],
  constraints: [
    #{ lhs: #{ x: 1, y: 1 }, op: "<=", rhs: 5 },
    #{ lhs: #{ x: 1 }, op: ">=", rhs: 2 },
    #{ lhs: #{ y: 1 }, op: ">=", rhs: 1 }
  ]
})
assert(smt_sat.sat)

sym y
let oe = ode_enclose(#{
  rhs: [y],
  vars: [y],
  t0: 0,
  y0: [1],
  dt: rat(1, 16),
  steps: 4,
  order: 6
})
assert(oe.verified)
assert_eq(oe.status, CERTIFIED)
assert(verify_cert(oe.cert))

let b_bug = bmc_check(#{ model: "mutex_buggy", mode: "bmc", k: 5 })
assert_eq(b_bug.status, REFUTED)
let b_fix = bmc_check(#{ model: "mutex_fixed", mode: "bmc", k: 4 })
assert_eq(b_fix.status, BOUNDED)
assert(verify_cert(b_fix.cert))
let b_ind = bmc_check(#{ model: "mutex_fixed", mode: "k_induction", k: 1 })
assert_eq(b_ind.status, PROVED)

let syn = synthesize(#{
  mode: "linear",
  input_vars: ["x"],
  param_min: -3,
  param_max: 3,
  input_min: -2,
  input_max: 2,
  target_params: [2, 1],
  exact_domain: true
})
assert_eq(syn.status, PROVED)

let sx = pauli_x()
let sy = pauli_y()
let sz = pauli_z()
assert(is_hermitian(sx).ok)
assert(is_unitary(sx).ok)
assert(verify_cert(is_hermitian(sx).cert))
let cm = commutator(sx, sy)
assert_eq(c_im(cm[0][0]), rat(2, 1))
let kz = kron(sx, sz)
assert_eq(len(kz), 4)
let ket0 = [complex(1, 0), complex(0, 0)]
let ex = expect(ket0, sz)
assert_eq(c_re(ex), rat(1, 1))
let hc = heisenberg_check(ket0, sx, sy)
assert(hc.ok)
assert_eq(hc.status, PROVED)
assert(verify_cert(hc.cert))

let sp = schrodinger_split_step(#{ n: 64, l: 20.0f, dt: 0.02f, steps: 20 })
assert_eq(sp.status, CHECKED)
let cn = schrodinger_cn(#{ n: 65, l: 20.0f, dt: 0.01f, steps: 20 })
assert_eq(cn.status, CHECKED)

let ht = pde_heat_1d(#{ n: 16, l: 1.0f, alpha: 0.01f, dt: 0.001f, steps: 10 })
assert_eq(ht.status, CHECKED)
let wv = pde_wave_1d(#{ n: 16, l: 1.0f, c: 1.0f, dt: 0.005f, steps: 10 })
assert_eq(wv.status, CHECKED)
let bg = pde_burgers_1d(#{ n: 16, l: 6.283185f, nu: 0.2f, dt: 0.005f, steps: 10 })
assert_eq(bg.status, CHECKED)
let ns2 = navier_stokes_2d(#{ n: 16, nu: 0.05f, dt: 0.01f, steps: 10, init: "taylor_green", scheme: "rk4" })
assert_eq(ns2.status, CHECKED)
assert(verify_cert(ns2.cert))

let svg = plot_curve_svg(#{ title: "Test", x_label: "x", y_label: "y", xs: [0.0f, 1.0f], ys: [0.0f, 1.0f], width: 200, height: 150 })
let hm = plot_heatmap_svg(#{ title: "HM", rows: 2, cols: 2, data: [0.0f, 1.0f, -1.0f, 0.5f], palette: "rdbu", width: 200, height: 150 })
assert(len(hm) > 20)
plot_svg("` + filepath.ToSlash(tmpSVG) + `", svg)
`
	ev, _, _, err := evalV2Snippet(t, src)
	if err != nil {
		t.Fatalf("smt/ode/bmc/quantum/pde/plot failed: %v", err)
	}
	cert := FinalizeAutoCert(strings.Repeat("b", 64), ev.Obligations)
	if cert.Schema != kernel.SchemaV2 {
		t.Fatalf("expected cert/v2, got %s", cert.Schema)
	}
	if err := kernel.Verify(cert); err != nil {
		t.Fatalf("kernel.Verify(cert/v2) failed: %v", err)
	}
}

func TestV2PDECFLViolation(t *testing.T) {
	src := `pde_heat_1d(#{ n: 5, length: 1.0f, alpha: 1.0f, dt: 1.0f, steps: 2, scheme: "ftcs" })`
	_, _, _, err := evalV2Snippet(t, src)
	if err == nil {
		t.Fatalf("expected E_CFL_VIOLATION, got nil")
	}
	re, ok := err.(*diag.RuntimeError)
	if !ok || re.Diag.Code != "E_CFL_VIOLATION" {
		t.Fatalf("expected E_CFL_VIOLATION, got %v", err)
	}
}

func TestV2VMBridgeHelper(t *testing.T) {
	dc, dn, da := NewVMDomainBridge(Options{})
	if dc == nil || dn == nil || da == nil {
		t.Fatalf("expected non-nil VM bridge callbacks")
	}
	ctx := &value.CallContext{Meter: value.NewMeter(1000)}
	res, handled, err := dc("complex", ctx, []value.Value{value.Int64(2), value.Int64(3)})
	if !handled || err != nil {
		t.Fatalf("bridge complex call failed: handled=%v err=%v", handled, err)
	}
	z, handled, err := da("+", []value.Value{res, res}, ctx)
	if !handled || err != nil {
		t.Fatalf("bridge complex add failed: handled=%v err=%v", handled, err)
	}
	if math.Abs(4.0-4.0) != 0 || z.Kind() != value.KindComplex {
		t.Fatalf("unexpected bridge result: %v", z)
	}
	// Verify obligations emitted by DomainCall are flushed cleanly via DomainNode("flush_obls", ...).
	matVal := value.List([]value.Value{
		value.List([]value.Value{value.Rat64(1, 1), value.Rat64(0, 1)}),
		value.List([]value.Value{value.Rat64(0, 1), value.Rat64(2, 1)}),
	})
	if _, handled, err := dc("mat_det", ctx, []value.Value{matVal}); !handled || err != nil {
		t.Fatalf("bridge mat_det failed: handled=%v err=%v", handled, err)
	}
	var flushed []kernel.Obligation
	_, handled, err = dn("flush_obls", nil, nil, ctx, func(o kernel.Obligation) {
		flushed = append(flushed, o)
	})
	if !handled || err != nil || len(flushed) != 1 || flushed[0].Rule != kernel.RuleMatCert {
		t.Fatalf("expected 1 flushed RuleMatCert obligation, got handled=%v err=%v flushed=%+v", handled, err, flushed)
	}
	// Second flush must be empty (no duplicates).
	flushed = nil
	_, _, _ = dn("flush_obls", nil, nil, ctx, func(o kernel.Obligation) {
		flushed = append(flushed, o)
	})
	if len(flushed) != 0 {
		t.Fatalf("expected empty second flush, got %d", len(flushed))
	}
}

func TestV2RedTeamFixes(t *testing.T) {
	// 1. atan2([0,0], [0,0]) must return E_RUNTIME_DOMAIN matching num.IVAtan2.
	t.Run("atan2_zero_zero_error", func(t *testing.T) {
		_, _, _, err := evalV2Snippet(t, `let z = interval(0, 0); atan2(z, z)`)
		if err == nil || !strings.Contains(err.Error(), "E_RUNTIME_DOMAIN") {
			t.Fatalf("expected E_RUNTIME_DOMAIN from atan2([0,0],[0,0]), got %v", err)
		}
	})

	// 2. Runtime CheckParCapture catches factory-returned closures and list-wrapped closures with E_PAR_MUTABLE_CAPTURE (skipping typecheck).
	t.Run("par_runtime_indirect_mutable_capture", func(t *testing.T) {
		for _, tc := range []struct {
			name string
			src  string
		}{
			{
				"make_inc",
				`fn make_inc() -> fn() -> Int {
  let mut x = 0
  || { x = x + 1; x }
}
let inc = make_inc()
par_map([1, 2, 3, 4], |i: Int| inc() + i, 4)`,
			},
			{
				"list_closure",
				`fn run() -> List[Int] {
  let mut x = 0
  let inc = || { x = x + 1; x }
  let fns = [inc]
  par_map([1, 2, 3, 4], |i: Int| (fns[0])() + i, 4)
}
run()`,
			},
		} {
			t.Run(tc.name, func(t *testing.T) {
				tmp := t.TempDir()
				p := filepath.Join(tmp, "p.noe")
				if err := os.WriteFile(p, []byte("module t\n"+tc.src+"\n"), 0o600); err != nil {
					t.Fatal(err)
				}
				g, lbag := loader.Load(p)
				if lbag != nil && lbag.HasErrors() {
					t.Fatalf("load: %v", lbag.Items)
				}
				// Bypass static typecheck to verify runtime CheckParCapture returns E_PAR_MUTABLE_CAPTURE (not E_IMMUTABLE).
				prog := &types.TypedProgram{Graph: g}
				_, err := Run(prog, Options{MaxSteps: 200_000})
				if err == nil || !strings.Contains(err.Error(), "E_PAR_MUTABLE_CAPTURE") {
					t.Fatalf("expected runtime E_PAR_MUTABLE_CAPTURE for %s, got %v", tc.name, err)
				}
			})
		}
	})

	// 3. smt_solve SAT emits SmtModelEvidence with populated Atoms (lia + eq) so tampered rat_env is rejected.
	t.Run("smt_model_atoms_and_lia_label", func(t *testing.T) {
		src := `
let r = smt_solve(#{
  vars: ["x"],
  int_vars: ["x"],
  constraints: [
    #{ lhs: #{ x: rat(1, 3) }, op: "<=", rhs: rat(1, 2) },
    #{ lhs: #{ x: 1 }, op: ">=", rhs: 0 },
  ],
  equalities: [["a", "b"]],
  disequalities: [["c", "d"]],
})
assert(r.sat)
assert_eq(r.status, PROVED)
assert(verify_cert(r.cert))
`
		ev, _, _, err := evalV2Snippet(t, src)
		if err != nil {
			t.Fatalf("smt_solve SAT failed: %v", err)
		}
		if len(ev.Obligations) != 1 {
			t.Fatalf("expected 1 obligation, got %d", len(ev.Obligations))
		}
		obl := ev.Obligations[0]
		var me kernel.SmtModelEvidence
		if err := json.Unmarshal(obl.Evidence, &me); err != nil {
			t.Fatalf("unmarshal SmtModelEvidence: %v", err)
		}
		if len(me.Atoms) < 4 {
			t.Fatalf("expected >= 4 atoms (2 lia + 2 eq), got %+v", me.Atoms)
		}
		hasLIA, hasEq := false, false
		for _, a := range me.Atoms {
			if a.Kind == "lia" {
				hasLIA = true
			}
			if a.Kind == "eq" {
				hasEq = true
			}
		}
		if !hasLIA || !hasEq {
			t.Fatalf("expected both lia and eq atoms, got %+v", me.Atoms)
		}
		// Tamper rat_env["x"] = "999" and ensure kernel.VerifyObligation rejects it!
		me.RatEnv["x"] = "999"
		tampered, err := kernel.NewObligation("tampered_smt", obl.Span, kernel.StatusProved, kernel.RuleSmtModel, obl.Goal, me)
		if err != nil {
			t.Fatalf("NewObligation: %v", err)
		}
		if err := kernel.VerifyObligation(&tampered); err == nil {
			t.Fatalf("expected kernel.VerifyObligation to REJECT tampered rat_env={x:999} with populated Atoms")
		}
	})

	// 4. Lexical shadowing preserves old binding for earlier closures.
	t.Run("lexical_shadowing", func(t *testing.T) {
		src := `
let x = 1
fn test_shadow() -> Int {
  let f1 = || x
  let x = 2
  let f2 = || {
    let f3 = || x
    let x = 3
    f3() * 10 + x
  }
  f1() * 100 + f2()
}
test_shadow()
`
		_, res, _, err := evalV2Snippet(t, src)
		if err != nil {
			t.Fatalf("shadowing eval failed: %v", err)
		}
		if value.FormatRepr(res) != "123" {
			t.Fatalf("expected 123, got %s", value.FormatRepr(res))
		}
	})

	// 5. ensures clause is enforced even when tail call would otherwise trampoline.
	t.Run("ensures_prevents_tail_trampoline", func(t *testing.T) {
		src := `
fn helper(v: Int) -> Int { v * v - v }
fn checked(x: Int) -> Int
  ensures result * result > 0
{
  helper(x)
}
checked(1)
`
		tmp := t.TempDir()
		p := filepath.Join(tmp, "ens.noe")
		if err := os.WriteFile(p, []byte("module t\n"+src+"\n"), 0o600); err != nil {
			t.Fatal(err)
		}
		g, lbag := loader.Load(p)
		if lbag != nil && lbag.HasErrors() {
			t.Fatalf("load: %v", lbag.Items)
		}
		prog, tbag := types.CheckProgram(g, types.Options{RuntimeContracts: true})
		if tbag != nil && tbag.HasErrors() {
			t.Fatalf("check: %v", tbag.Items)
		}
		_, err := Run(prog, Options{RuntimeContracts: true})
		if err == nil || !strings.Contains(err.Error(), "E_RUNTIME_ASSERT") {
			t.Fatalf("expected E_RUNTIME_ASSERT, got %v", err)
		}
	})

	// 6. Lazy range in for loop handles MinInt64..MaxInt64 with break.
	t.Run("lazy_for_range_break", func(t *testing.T) {
		src := `
let mut c = 0
for i in -9223372036854775808..9223372036854775807 {
  c = c + 1
  break
}
c
`
		_, res, _, err := evalV2Snippet(t, src)
		if err != nil {
			t.Fatalf("lazy for range failed: %v", err)
		}
		if value.FormatRepr(res) != "1" {
			t.Fatalf("expected 1, got %s", value.FormatRepr(res))
		}
	})

	// 7. convertSmtLemmasToKernel converts EUF congruence lemma and rejects bv_blast honestly.
	t.Run("convert_euf_and_bv_blast", func(t *testing.T) {
		eufLem := smt.TLemma{
			Kind:   "euf",
			Clause: rup.Clause{rup.Lit(0, true), rup.Lit(1, false)},
			EUF: &smt.EUFCert{
				LHS:      "f(a)",
				RHS:      "f(b)",
				Premises: []int32{rup.Lit(0, false)},
				Steps: []smt.EUFStep{
					{Kind: "congruence", From: "f(a)", To: "f(b)", Pairs: [][2]string{{"a", "b"}}},
					{Kind: "assert", From: "a", To: "b", Lit: rup.Lit(0, false)},
				},
			},
		}
		atoms := []kernel.SmtAtom{
			{Var: 0, Kind: "eq", Expr: "a == b"},
			{Var: 1, Kind: "eq", Expr: "f(a) == f(b)"},
		}
		kl, _, _, ok := convertSmtLemmasToKernel([]smt.TLemma{eufLem}, atoms, 2, nil)
		if !ok || len(kl) != 1 || kl[0].Theory != "euf" || kl[0].Euf == nil {
			t.Fatalf("expected converted euf lemma, got ok=%v kl=%+v", ok, kl)
		}
		if len(kl[0].Euf.Steps) != 2 || kl[0].Euf.Steps[0].Kind != "premise" || kl[0].Euf.Steps[1].Kind != "cong" || kl[0].Euf.Steps[1].Func != "f" {
			t.Fatalf("unexpected euf steps: %+v", kl[0].Euf.Steps)
		}
		ev := kernel.SmtUnsatEvidence{
			NumVars: 2,
			Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(1, true)}},
			Atoms:   atoms,
			Lemmas:  kl,
			Trace:   []rup.Clause{{}},
		}
		obl, err := kernel.NewObligation("euf_cong", diag.Span{}, kernel.StatusRefuted, kernel.RuleSmtUnsat, "EUF UNSAT", ev)
		if err != nil {
			t.Fatalf("NewObligation: %v", err)
		}
		if err := kernel.VerifyObligation(&obl); err != nil {
			t.Fatalf("kernel rejected valid converted EUF congruence cert: %v", err)
		}

		// bv_blast without payload must return ok=false cleanly.
		if _, _, _, ok := convertSmtLemmasToKernel([]smt.TLemma{{Kind: "bv_blast"}}, atoms, 2, nil); ok {
			t.Fatalf("expected bv_blast without payload to return ok=false")
		}
	})

	// 8. End-to-end smt_solve EUF transitivity UNSAT emits a kernel-verified RuleSmtUnsat cert.
	t.Run("euf_transitivity_end_to_end", func(t *testing.T) {
		src := `
let r = smt_solve(#{
  equalities: [["a", "b"], ["b", "c"]],
  disequalities: [["a", "c"]],
})
assert(!r.sat)
assert_eq(r.status, REFUTED)
assert(verify_cert(r.cert))
`
		ev, _, _, err := evalV2Snippet(t, src)
		if err != nil {
			t.Fatalf("EUF transitivity smt_solve failed: %v", err)
		}
		if len(ev.Obligations) != 1 || ev.Obligations[0].Rule != kernel.RuleSmtUnsat {
			t.Fatalf("expected 1 verified RuleSmtUnsat obligation, got %+v", ev.Obligations)
		}
	})
}
