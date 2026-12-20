package tests

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"noether/internal/dim"
	"noether/internal/kernel"
	"noether/internal/loader"
	"noether/internal/sym"
	"noether/internal/types"
)

func writeTempNoe(t *testing.T, dir, name, src string) string {
	t.Helper()
	p := filepath.Join(dir, name)
	if err := os.WriteFile(p, []byte(src), 0o600); err != nil {
		t.Fatalf("write %s: %v", p, err)
	}
	return p
}

func runCLIWithTimeout(bin, workDir string, timeout time.Duration, args ...string) (cmdResult, bool) {
	ctx, cancel := context.WithTimeout(context.Background(), timeout)
	defer cancel()

	cmd := exec.CommandContext(ctx, bin, args...)
	cmd.Dir = workDir
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	err := cmd.Run()

	res := cmdResult{stdout: stdout.String(), stderr: stderr.String()}
	if err == nil {
		return res, false
	}
	if errors.Is(ctx.Err(), context.DeadlineExceeded) {
		return res, true
	}
	var exitErr *exec.ExitError
	if errors.As(err, &exitErr) {
		res.exitCode = exitErr.ExitCode()
		return res, false
	}
	res.exitCode = -1
	res.stderr += err.Error()
	return res, false
}

func runNoeCheck(t *testing.T, bin, dir, name, src string) (cmdResult, []diagEntry) {
	t.Helper()
	p := writeTempNoe(t, dir, name, src)
	res := runCLI(t, dir, 5*time.Second, bin, "check", "--json", p)
	diags, _ := parseDiagnostics(res.stdout)
	if len(diags) == 0 {
		diags, _ = parseDiagnostics(res.stderr)
	}
	return res, diags
}

func runNoeCheckStrict(t *testing.T, bin, dir, name, src string) (cmdResult, []diagEntry) {
	t.Helper()
	p := writeTempNoe(t, dir, name, src)
	res := runCLI(t, dir, 5*time.Second, bin, "check", "--strict", "--json", p)
	diags, _ := parseDiagnostics(res.stdout)
	if len(diags) == 0 {
		diags, _ = parseDiagnostics(res.stderr)
	}
	return res, diags
}

func runNoeRun(t *testing.T, bin, dir, name, src string) cmdResult {
	t.Helper()
	p := writeTempNoe(t, dir, name, src)
	return runCLI(t, dir, 5*time.Second, bin, "run", p)
}

func runNoeRunCert(t *testing.T, bin, dir, name, src string) (cmdResult, string) {
	t.Helper()
	p := writeTempNoe(t, dir, name, src)
	certPath := filepath.Join(dir, strings.TrimSuffix(name, ".noe")+".cert.json")
	res := runCLI(t, dir, 5*time.Second, bin, "run", "--cert", certPath, p)
	return res, certPath
}

func diagCodes(diags []diagEntry) string {
	var parts []string
	for _, d := range diags {
		s := d.Code
		if d.ProofStatus != "" {
			s += "(" + d.ProofStatus + ")"
		}
		if d.Severity != "" {
			s = d.Severity + ":" + s
		}
		parts = append(parts, s)
	}
	return strings.Join(parts, ", ")
}

func hasDiagCode(diags []diagEntry, code string) bool {
	for _, d := range diags {
		if d.Code == code {
			return true
		}
	}
	return false
}

func TestRedTeamTypes_1_DimensionalAnalysis(t *testing.T) {
	bin := buildNoetherBin(t)
	tmp := t.TempDir()

	// Soundness baselines that MUST reject.
	soundReject := []struct {
		name string
		src  string
		want string
	}{
		{"sin_unitful", `let x = sin(1 [m])`, "E_DIM_NOT_DIMENSIONLESS"},
		{"cos_unitful", `let x = cos(1 [s])`, "E_DIM_NOT_DIMENSIONLESS"},
		{"tan_unitful", `let x = tan(1 [kg])`, "E_DIM_NOT_DIMENSIONLESS"},
		{"exp_unitful", `let x = exp(1 [m])`, "E_DIM_NOT_DIMENSIONLESS"},
		{"ln_unitful", `let x = ln(2 [m])`, "E_DIM_NOT_DIMENSIONLESS"},
		{"add_mismatch", `let x = 1 [m] + 1 [s]`, "E_DIM_MISMATCH"},
		{"cmp_mismatch", `let b = 1 [m] < 1 [s]`, "E_DIM_MISMATCH"},
		{"zero_lit_plus_dim", `let x = 0 + 1 [m]`, "E_DIM_MISMATCH"},
		{"zero_qty_mismatch", `let x = 0 [m] + 0 [s]`, "E_DIM_MISMATCH"},
		{"frac_power_mismatch", `let x = sqrt(9.0 [m^2]) + 1.0 [s]`, "E_DIM_MISMATCH"},
		{"cbrt_vs_sqrt_mismatch", `let x = (8.0 [m^3])^(1/3) + (4.0 [m^3])^(1/2)`, "E_DIM_MISMATCH"},
		{"nonconst_exp_dim", `let n = 2; let x = (2 [m])^n`, "E_DIM_NONCONST_EXP"},
		{"unitful_exp", `let x = (2 [m])^(2 [s])`, "E_DIM_NOT_DIMENSIONLESS"},
	}
	for _, tc := range soundReject {
		t.Run("reject/"+tc.name, func(t *testing.T) {
			res, diags := runNoeCheck(t, bin, tmp, tc.name+".noe", tc.src+"\n")
			if res.exitCode == 0 || !hasDiagCode(diags, tc.want) {
				t.Errorf("expected %s (nonzero exit), got exit=%d diags=[%s]", tc.want, res.exitCode, diagCodes(diags))
			}
		})
	}

	// Soundness baselines that MUST pass check (and run where runtime supports it).
	soundAccept := []struct {
		name string
		src  string
	}{
		{"sin_m_over_m", `let x = sin(1 [m/m]); println(x)`},
		{"sin_cancel_var", `let a = 2.0 [m]; let b = 1.0 [m]; let x = sin(a / b); println(x)`},
		{"sqrt_m2", `let x: Qty[L] = sqrt(9.0 [m^2]); println(x)`},
		{"sqrt_m2_plus_m", `let x = sqrt(9.0 [m^2]) + 1.0 [m]; println(x)`},
	}
	for _, tc := range soundAccept {
		t.Run("accept/"+tc.name, func(t *testing.T) {
			res, diags := runNoeCheck(t, bin, tmp, tc.name+".noe", tc.src+"\n")
			if res.exitCode != 0 {
				t.Errorf("expected check exit=0, got %d diags=[%s]", res.exitCode, diagCodes(diags))
			}
			rres := runNoeRun(t, bin, tmp, tc.name+"_run.noe", tc.src+"\n")
			if rres.exitCode != 0 {
				t.Errorf("expected run exit=0, got %d stderr=%q", rres.exitCode, rres.stderr)
			}
		})
	}

	// FINDING: (8.0 [m^3])^(1/3) passes static check as Qty[L], fails at runtime (fractional exp on Rat).
	t.Run("finding/cbrt_m3_runtime_fail", func(t *testing.T) {
		src := "let x: Qty[L] = (8.0 [m^3])^(1/3)\nprintln(x)\n"
		cres, cdiags := runNoeCheck(t, bin, tmp, "cbrt_m3.noe", src)
		rres := runNoeRun(t, bin, tmp, "cbrt_m3_r.noe", src)
		t.Logf("FINDING [MEDIUM] cbrt_m3: check exit=%d diags=[%s] | run exit=%d stderr=%q",
			cres.exitCode, diagCodes(cdiags), rres.exitCode, strings.TrimSpace(rres.stderr))
	})

	// FINDING: Static sqrt(Qty[Int, m^2]) claims Qty[Rat, L] (rejects Qty[Interval, L]), runtime returns Interval [3, 3] [L^1].
	t.Run("finding/sqrt_int_qty_type_drift", func(t *testing.T) {
		src := "let x: Qty[Rat, L] = sqrt(9 [m^2])\nlet y: Qty[Interval, L] = sqrt(9 [m^2])\n"
		cres, cdiags := runNoeCheck(t, bin, tmp, "sqrt_int_qty.noe", src)
		rres := runNoeRun(t, bin, tmp, "sqrt_int_qty_r.noe", "println(sqrt(9 [m^2]))\n")
		t.Logf("FINDING [MEDIUM] sqrt_int_qty: check exit=%d diags=[%s] | run exit=%d stdout=%q",
			cres.exitCode, diagCodes(cdiags), rres.exitCode, strings.TrimSpace(rres.stdout))
	})

	// FINDING: pow(2, 3 [m]) silently passes static check when base is dimensionless; fails at runtime.
	t.Run("finding/pow_dimensionless_unitful_exp", func(t *testing.T) {
		src := "let x = pow(2, 3 [m])\nprintln(x)\n"
		cres, cdiags := runNoeCheck(t, bin, tmp, "pow_unitful_exp.noe", src)
		rres := runNoeRun(t, bin, tmp, "pow_unitful_exp_r.noe", src)
		t.Logf("FINDING [MEDIUM] pow(2, 3[m]): check exit=%d diags=[%s] | run exit=%d stderr=%q",
			cres.exitCode, diagCodes(cdiags), rres.exitCode, strings.TrimSpace(rres.stderr))
	})

	// FINDING: Dual dimension contradiction between types/check.go:1591-1595 and eval/builtins.go:1175-1188.
	t.Run("finding/dual_seed_dim_contradiction", func(t *testing.T) {
		src := "let d = dual(5.0 [m], 1.0 [s])\nlet dv: Qty[L/T] = dual_deriv(d)\nprintln(dv)\n"
		cres, cdiags := runNoeCheck(t, bin, tmp, "dual_dim_contra.noe", src)
		rres := runNoeRun(t, bin, tmp, "dual_dim_contra_r.noe", src)
		t.Logf("FINDING [HIGH] dual(5.0[m], 1.0[s]): check Qty[L/T] exit=%d diags=[%s] | run exit=%d stdout=%q",
			cres.exitCode, diagCodes(cdiags), rres.exitCode, strings.TrimSpace(rres.stdout))
	})

	// Direct sym.Dual soundness check.
	t.Run("accept/dual_direct_sym", func(t *testing.T) {
		dL := dim.BaseSI(dim.L)
		dT := dim.BaseSI(dim.T)
		a := sym.DualVar(3.0, dL)
		b := sym.DualVar(2.0, dT)
		if _, err := a.Add(b); err == nil {
			t.Errorf("expected Dual.Add to reject mismatched seed dims")
		}
		if _, err := a.Mul(b); err == nil {
			t.Errorf("expected Dual.Mul to reject mismatched seed dims")
		}
		if _, err := a.Sin(); err == nil {
			t.Errorf("expected Dual.Sin to reject unitful value")
		}
		sq, err := a.Mul(a)
		if err != nil {
			t.Fatalf("Dual.Mul same seed failed: %v", err)
		}
		if !sq.DimDeriv().Equal(dL) {
			t.Errorf("expected DimDeriv=L, got %s", sq.DimDeriv())
		}
	})

	// FINDING: 1 / 0[s] bypasses static div-by-zero check (evalConstArithRat ignores QtyLit).
	t.Run("finding/div_zero_qty_bypass", func(t *testing.T) {
		src := "let x = 1 / 0 [s]\n"
		cres, cdiags := runNoeCheck(t, bin, tmp, "div_zero_qty.noe", src)
		rres := runNoeRun(t, bin, tmp, "div_zero_qty_r.noe", src)
		t.Logf("FINDING [LOW] 1 / 0[s]: check exit=%d diags=[%s] | run exit=%d stderr=%q",
			cres.exitCode, diagCodes(cdiags), rres.exitCode, strings.TrimSpace(rres.stderr))
	})

	// FINDING: 9 transcendentals declared in types/builtins.go but undefined in eval/builtins.go.
	t.Run("finding/unimplemented_transcendentals", func(t *testing.T) {
		var missing []string
		for _, fn := range []string{"asin", "acos", "atan", "sinh", "cosh", "tanh", "log", "log2", "log10"} {
			src := fmt.Sprintf("let x = %s(0.5)\n", fn)
			cres, _ := runNoeCheck(t, bin, tmp, "tr_"+fn+".noe", src)
			rres := runNoeRun(t, bin, tmp, "tr_"+fn+"_r.noe", src)
			if cres.exitCode == 0 && rres.exitCode != 0 {
				missing = append(missing, fn)
			}
		}
		t.Logf("FINDING [HIGH] transcendentals check=0 run=E_UNDEFINED (%d): %v", len(missing), missing)
	})
}

func TestRedTeamTypes_2_NumericPromotionsAndHonesty(t *testing.T) {
	bin := buildNoetherBin(t)
	tmp := t.TempDir()

	mustReject := []struct {
		name string
		src  string
		want string
	}{
		{"float_to_rat_assign", `let x: Rat = 1.5f`, "E_TYPE_MISMATCH"},
		{"float_to_rat_fn", `fn f(x: Rat) -> Rat { x }; let y = f(1.5f)`, "E_TYPE_MISMATCH"},
		{"interval_plus_float", `let x = interval(1, 2) + 1.0f`, "E_PROMO_UNCERTIFIED"},
		{"float_plus_interval", `let x = 1.0f + interval(1, 2)`, "E_PROMO_UNCERTIFIED"},
		{"int_to_float_assign", `let x: Float = 1`, "E_TYPE_MISMATCH"},
		{"rat_to_float_assign", `let x: Float = 1.5`, "E_TYPE_MISMATCH"},
		{"interval_to_float_assign", `let x: Float = interval(1, 2)`, "E_PROMO_UNCERTIFIED"},
		{"tribool_if", `let a = interval(0, 2); let b = interval(1, 3); if a < b { 1 } else { 2 }`, "E_INTERVAL_COERCE"},
		{"tribool_while", `let a = interval(0, 2); let b = interval(1, 3); while a < b { break }`, "E_INTERVAL_COERCE"},
		{"tribool_and_if", `let a = interval(0, 2); let b = interval(1, 3); if true && (a < b) { 1 } else { 2 }`, "E_INTERVAL_COERCE"},
		{"tribool_or_if", `let a = interval(0, 2); let b = interval(1, 3); if false || (a < b) { 1 } else { 2 }`, "E_INTERVAL_COERCE"},
		{"tribool_not_if", `let a = interval(0, 2); let b = interval(1, 3); if !(a < b) { 1 } else { 2 }`, "E_INTERVAL_COERCE"},
		{"div_zero_int_lit", `let x = 1 / 0`, "E_VC_REFUTED"},
		{"div_zero_rat_lit", `let x = 1.5 / 0.0`, "E_VC_REFUTED"},
	}
	for _, tc := range mustReject {
		t.Run("reject/"+tc.name, func(t *testing.T) {
			res, diags := runNoeCheck(t, bin, tmp, tc.name+".noe", tc.src+"\n")
			if res.exitCode == 0 || !hasDiagCode(diags, tc.want) {
				t.Errorf("expected %s (nonzero exit), got exit=%d diags=[%s]", tc.want, res.exitCode, diagCodes(diags))
			}
		})
	}

	t.Run("accept/rat_to_interval", func(t *testing.T) {
		src := "let x: Interval = 1/3\nlet y: Interval = interval(1, 2) + 1/3\nprintln(x, y)\n"
		cres, cdiags := runNoeCheck(t, bin, tmp, "rat_to_iv.noe", src)
		if cres.exitCode != 0 {
			t.Errorf("expected Rat->Interval check exit=0, got %d diags=[%s]", cres.exitCode, diagCodes(cdiags))
		}
		rres := runNoeRun(t, bin, tmp, "rat_to_iv_r.noe", src)
		if rres.exitCode != 0 {
			t.Errorf("expected Rat->Interval run exit=0, got %d stderr=%q", rres.exitCode, rres.stderr)
		}
	})

	// Findings in Category 2.
	findings := []struct{ name, src string }{
		{"div_zero_float_static_miss", "let x = 1.5f / 0.0f\n"},
		{"div_zero_interval_static_miss", "let x = interval(1, 2) / interval(0, 0)\n"},
		{"int_mod_zero_static_miss", "let x = 5 % 0\n"},
		{"float_mod_zero_returns_nan", "let x = 5.0f % 0.0f\nprintln(x)\n"},
		{"zero_pow_neg1_static_miss", "let x = 0 ^ -1\n"},
		{"tribool_and_tvar_in_if", "fn f(x) { let a = interval(0, 2); let b = interval(1, 3); if x && (a < b) { 1 } else { 2 } }\n"},
		{"tribool_and_int", "let a = interval(0, 2); let b = interval(1, 3); let c = (a < b) && 123\n"},
		{"sym_plus_float_static_accept", "sym x\nlet y = x + 1.5f\n"},
		{"if_branch_type_mismatch", "let x = if true { 1.5f } else { \"hello\" }\nlet y: Float = x\n"},
		{"cmp_int_string_static_accept", "let b = 1 < \"hi\"\n"},
	}
	for _, tc := range findings {
		t.Run("finding/"+tc.name, func(t *testing.T) {
			cres, cdiags := runNoeCheckStrict(t, bin, tmp, "f2_"+tc.name+".noe", tc.src)
			rres := runNoeRun(t, bin, tmp, "f2_"+tc.name+"_r.noe", tc.src)
			t.Logf("FINDING %s: strict_check exit=%d diags=[%s] | run exit=%d stdout=%q stderr=%q",
				tc.name, cres.exitCode, diagCodes(cdiags), rres.exitCode, strings.TrimSpace(rres.stdout), strings.TrimSpace(rres.stderr))
		})
	}
}

func TestRedTeamTypes_3_RefinementsAndVCs(t *testing.T) {
	bin := buildNoetherBin(t)
	tmp := t.TempDir()

	// Must NEVER falsely prove nonlinear or quantified VCs.
	mustNotProve := []struct{ name, src string }{
		{"nonlinear_theorem", "theorem nl(x: Int, y: Int) { x * x + y * y >= 0 } by auto\n"},
		{"quantified_theorem", "theorem q(n: Int) { forall k in 0..10: k * k >= 0 } by auto\n"},
	}
	for _, tc := range mustNotProve {
		t.Run("honest_unknown/"+tc.name, func(t *testing.T) {
			cres, cdiags := runNoeCheckStrict(t, bin, tmp, "u3_"+tc.name+".noe", tc.src)
			if cres.exitCode == 0 {
				t.Errorf("CRITICAL: %s falsely passed strict check as PROVED!", tc.name)
			}
			if !hasDiagCode(cdiags, "E_VC_UNPROVED") {
				t.Errorf("expected E_VC_UNPROVED, got [%s]", diagCodes(cdiags))
			}
		})
	}

	// Adversarial soundness probes (all use valid Noether syntax).
	probes := []struct{ name, src string }{
		{
			"loop_invariant_not_preserved",
			"let mut i = 10\nwhile i > 0\n    invariant i >= 0\n{\n    i = i - 5\n}\nlet ok: { v: Int | v >= 0 } = i\n",
		},
		{
			"loop_invariant_decreasing_past_zero",
			"let mut i = 0\nwhile i < 10\n    invariant i >= 0\n{\n    i = i - 1\n}\nlet ok: { v: Int | v >= 0 } = i\n",
		},
		{
			"let_mut_branch_havoc_leak",
			"let mut x = 5\nif true {\n    x = -1\n}\nlet pos: { v: Int | v > 0 } = x\n",
		},
		{
			"let_mut_elseif_loop_havoc_miss",
			"let mut x = 5\nlet mut c = true\nwhile c\n    invariant x > 0\n{\n    if false {\n        c = false\n    } else if true {\n        x = -10\n        c = false\n    }\n}\nlet pos: { v: Int | v > 0 } = x\n",
		},
		{
			"closure_capture_mut_havoc_miss",
			"let mut x = 5\nlet clobber = || { x = -1 }\nclobber()\nlet pos: { v: Int | v > 0 } = x\n",
		},
		{
			"div_zero_under_where",
			"fn div_bad(x: Int, d: { v: Int | v >= 0 }) -> Rat { x / d }\n",
		},
		{
			"requires_violation_at_callsite",
			"fn need_pos(x: Int) -> Int\n    requires x > 0\n{\n    x\n}\nlet bad = need_pos(-5)\n",
		},
		{
			"tail_refined_return_unchecked",
			"fn bad_tail() -> { v: Int | v > 0 } {\n    -1\n}\n",
		},
		{
			"fn_no_tail_wrong_return_type",
			"fn bad_ret() -> Int {\n    let x = 1\n}\n",
		},
		{
			"refined_nonarith_val_free_binder_capture",
			"let v = 10\nlet bad: { v: Int | v > 0 } = if true { -1 } else { -1 }\n",
		},
		{
			"refined_inside_tuple_dropped",
			"let p: ({ v: Int | v > 0 }, Int) = (-1, 0)\n",
		},
		{
			"refined_inside_record_dropped",
			"let r: { a: { v: Int | v > 0 } } = { a: -1 }\n",
		},
		{
			"let_shadowing_explosion",
			"let x = 5\n{\n    let x = -1\n    let boom: { v: Int | v > 1000 } = 0\n}\n",
		},
		{
			"theorem_param_shadowing_global_explosion",
			"let x = 5\ntheorem boom(x: Int) requires x < 0 { 1 == 2 } by auto\n",
		},
		{
			"fn_param_shadowing_global_explosion",
			"let x = 5\nfn boom(x: { v: Int | v < 0 }) -> { v: Int | v > 100 } {\n    return -999\n}\n",
		},
		{
			"nonlinear_assumption_false_refute",
			"theorem nl_assump(x: Int) requires x * x == -1 { x > 0 } by auto\n",
		},
		{
			"int_gap_false_lra_refute",
			"theorem int_gap(x: Int) requires x > 0 && x < 1 { false } by auto\n",
		},
		{
			"impure_call_equality_not_havoced",
			"fn f(x: Int) -> Int { x }\nlet mut x = 1\nlet a = f(x)\nx = 2\ntheorem bad_eq() { a == f(x) } by auto\n",
		},
		{
			"eval_theorem_ignores_requires",
			"theorem eq_req(x: Int, y: Int) requires x == y { x == y } by auto\n",
		},
		{
			"ensures_result_undefined_in_checker",
			"fn liar(x: Int) -> Int ensures result > 0 { -1 }\n",
		},
	}
	for _, tc := range probes {
		t.Run("finding/"+tc.name, func(t *testing.T) {
			cres, cdiags := runNoeCheckStrict(t, bin, tmp, "f3_"+tc.name+".noe", tc.src)
			t.Logf("FINDING %s: strict_check exit=%d diags=[%s]", tc.name, cres.exitCode, diagCodes(cdiags))
			if tc.name == "eval_theorem_ignores_requires" {
				rres := runNoeRun(t, bin, tmp, "f3_"+tc.name+"_r.noe", tc.src)
				t.Logf("  run exit=%d stderr=%q", rres.exitCode, strings.TrimSpace(rres.stderr))
			}
		})
	}
}

func TestRedTeamTypes_4_GeneralLanguageAndCS(t *testing.T) {
	bin := buildNoetherBin(t)
	tmp := t.TempDir()

	// Unhashable map keys that MUST be rejected statically.
	mustRejectKeys := []struct{ name, src string }{
		{"float_key", `let m = #{ 1.5f: "a" }`},
		{"interval_key", `let m = #{ interval(1, 2): "a" }`},
		{"fn_key_paren", `let f = |x: Int| x; let m = #{ (f): "a" }`},
		{"fn_key_inline", `let m = #{ |x: Int| x: "a" }`},
		{"sym_key_paren", `sym x; let m = #{ (x): "a" }`},
	}
	for _, tc := range mustRejectKeys {
		t.Run("reject_key/"+tc.name, func(t *testing.T) {
			cres, cdiags := runNoeCheck(t, bin, tmp, "rk_"+tc.name+".noe", tc.src+"\n")
			if cres.exitCode == 0 || !hasDiagCode(cdiags, "E_TYPE_MISMATCH") {
				t.Errorf("expected E_TYPE_MISMATCH, got exit=%d diags=[%s]", cres.exitCode, diagCodes(cdiags))
			}
		})
	}

	// Compound unhashable map keys accepted statically (IsValidMapKey default: return true).
	compoundKeyProbes := []struct{ name, src string }{
		{"list_key", `let m = #{ [1, 2]: "a" }`},
		{"map_key_var", `let inner = #{ "k": 1 }; let m = #{ (inner): "a" }`},
		{"tuple_key", `let m = #{ (1, 2): "a" }`},
		{"map_type_list_key", `let m: Map[List[Int], Int] = #{}`},
		{"map_type_tuple_float_key", `let m: Map[(Float, Int), Int] = #{}`},
	}
	for _, tc := range compoundKeyProbes {
		t.Run("finding_key/"+tc.name, func(t *testing.T) {
			cres, cdiags := runNoeCheck(t, bin, tmp, "fk_"+tc.name+".noe", tc.src+"\n")
			rres := runNoeRun(t, bin, tmp, "fk_"+tc.name+"_r.noe", tc.src+"\n")
			t.Logf("FINDING mapkey/%s: check exit=%d diags=[%s] | run exit=%d stderr=%q",
				tc.name, cres.exitCode, diagCodes(cdiags), rres.exitCode, strings.TrimSpace(rres.stderr))
		})
	}

	// Match, ADT, closure, and parser DoS probes.
	langProbes := []struct{ name, src string }{
		{"nonexhaustive_bool", "fn f(b: Bool) -> Int { match b { true => 1 } }\n"},
		{"nonexhaustive_tribool", "let a = interval(0, 2)\nlet b = interval(1, 3)\nmatch a < b { true => 1 }\n"},
		{"nonexhaustive_option_nested", "fn f(o: Option[Option[Int]]) -> Int { match o { Some(None) => 0, None => 1 } }\n"},
		{"unreachable_arm_after_wild", "type C = R | G\nfn f(c: C) -> Int { match c { _ => 0, R => 1 } }\n"},
		{"match_arm_type_mismatch", "fn f(b: Bool) -> Int { match b { true => 1, false => \"oops\" } }\n"},
		{"adt_ctor_arg_type_mismatch", "type Box = Wrap(String)\nlet b = Wrap(123)\n"},
		{"assign_index_static_vs_run", "let a = [1, 2, 3]\na[0] = 99\n"},
		{"assign_field_static_vs_run", "let r = { x: 1 }\nr.x = 2\n"},
	}
	for _, tc := range langProbes {
		t.Run("finding_lang/"+tc.name, func(t *testing.T) {
			cres, cdiags := runNoeCheck(t, bin, tmp, "fl_"+tc.name+".noe", tc.src)
			rres := runNoeRun(t, bin, tmp, "fl_"+tc.name+"_r.noe", tc.src)
			t.Logf("FINDING lang/%s: check exit=%d diags=[%s] | run exit=%d stderr=%q",
				tc.name, cres.exitCode, diagCodes(cdiags), rres.exitCode, strings.TrimSpace(rres.stderr))
		})
	}

	t.Run("accept/recursive_adt_and_closure_mut", func(t *testing.T) {
		src := "type Expr = Num(Int) | Neg(Expr)\nfn eval_e(e: Expr) -> Int { match e { Num(n) => n, Neg(x) => -eval_e(x) } }\nlet mut c = 0\nlet inc = || { c = c + 1; c }\nprintln(eval_e(Neg(Num(7))), inc(), inc(), c)\n"
		cres, cdiags := runNoeCheck(t, bin, tmp, "rec_closure.noe", src)
		if cres.exitCode != 0 {
			t.Errorf("check failed: exit=%d diags=[%s]", cres.exitCode, diagCodes(cdiags))
		}
		rres := runNoeRun(t, bin, tmp, "rec_closure_r.noe", src)
		if rres.exitCode != 0 || strings.TrimSpace(rres.stdout) != "-7 1 2 2" {
			t.Errorf("run unexpected: exit=%d out=%q err=%q", rres.exitCode, rres.stdout, rres.stderr)
		}
	})

	// Parser infinite loop DoS (bounded safely at 300ms).
	t.Run("finding_dos/parser_infinite_loop", func(t *testing.T) {
		p := writeTempNoe(t, tmp, "hang.noe", "let f = fn(x: Int) { x }\n")
		_, timedOut := runCLIWithTimeout(bin, tmp, 300*time.Millisecond, "ast", p)
		t.Logf("FINDING [HIGH] parser infinite loop on `let f = fn(x: Int) { x }`: timedOut=%v", timedOut)
	})

	// Module loader tests: diamond import, cycle, missing import, named import matching.
	t.Run("loader/cycle_import", func(t *testing.T) {
		cd := filepath.Join(tmp, "cycle")
		_ = os.MkdirAll(cd, 0o755)
		aPath := writeTempNoe(t, cd, "a.noe", "import b\npub fn fa() -> Int { 1 }\n")
		writeTempNoe(t, cd, "b.noe", "import a\npub fn fb() -> Int { 2 }\n")
		_, bag := loader.Load(aPath)
		hasCycle := false
		for _, d := range bag.Items {
			if d.Severity == "error" && d.Code == "E_IMPORT_CYCLE" {
				hasCycle = true
			}
		}
		if !hasCycle {
			t.Errorf("expected E_IMPORT_CYCLE, got %v", bag.Items)
		}
	})

	t.Run("loader/missing_import", func(t *testing.T) {
		md := filepath.Join(tmp, "missing")
		_ = os.MkdirAll(md, 0o755)
		mPath := writeTempNoe(t, md, "main.noe", "import does_not_exist\n")
		_, bag := loader.Load(mPath)
		hasNF := false
		for _, d := range bag.Items {
			if d.Severity == "error" && d.Code == "E_IMPORT_NOT_FOUND" {
				hasNF = true
			}
		}
		if !hasNF {
			t.Errorf("expected E_IMPORT_NOT_FOUND, got %v", bag.Items)
		}
	})

	t.Run("finding_loader/diamond_and_named_imports", func(t *testing.T) {
		dd := filepath.Join(tmp, "diamond")
		_ = os.MkdirAll(dd, 0o755)
		writeTempNoe(t, dd, "base.noe", "pub fn base_val() -> Int { 42 }\n")
		writeTempNoe(t, dd, "left.noe", "import base\npub fn left_val() -> Int { base_val() + 1 }\n")
		writeTempNoe(t, dd, "right.noe", "import base\npub fn right_val() -> Int { base_val() + 2 }\n")
		mainPath := writeTempNoe(t, dd, "main.noe", "import left\nimport right\nprintln(left_val(), right_val())\n")
		cres, _ := runCLIWithTimeout(bin, dd, 5*time.Second, "check", "--json", mainPath)
		rres, _ := runCLIWithTimeout(bin, dd, 5*time.Second, "run", mainPath)
		t.Logf("FINDING [HIGH] bare diamond import (`import base`): check=%d run=%d stderr=%q",
			cres.exitCode, rres.exitCode, strings.TrimSpace(rres.stderr))

		// Working filename diamond import: import "base.noe"
		dd2 := filepath.Join(tmp, "diamond2")
		_ = os.MkdirAll(dd2, 0o755)
		writeTempNoe(t, dd2, "base.noe", "pub fn base_val() -> Int { 42 }\n")
		writeTempNoe(t, dd2, "left.noe", "import \"base.noe\"\npub fn left_val() -> Int { base_val() + 1 }\n")
		writeTempNoe(t, dd2, "right.noe", "import \"base.noe\"\npub fn right_val() -> Int { base_val() + 2 }\n")
		main2 := writeTempNoe(t, dd2, "main.noe", "import \"left.noe\"\nimport \"right.noe\"\nprintln(left_val(), right_val())\n")
		c2, _ := runCLIWithTimeout(bin, dd2, 5*time.Second, "check", "--json", main2)
		r2, _ := runCLIWithTimeout(bin, dd2, 5*time.Second, "run", main2)
		if c2.exitCode != 0 || r2.exitCode != 0 {
			t.Errorf("expected import \"base.noe\" diamond to pass: check=%d run=%d err=%q", c2.exitCode, r2.exitCode, r2.stderr)
		}

		// Missing named import silently ignored
		mMiss := writeTempNoe(t, dd2, "miss_named.noe", "import \"base.noe\" { NoSuchName }\n")
		cm, _ := runCLIWithTimeout(bin, dd2, 5*time.Second, "check", "--json", mMiss)
		t.Logf("FINDING [LOW] missing named import (`import \"base.noe\" { NoSuchName }`): check exit=%d", cm.exitCode)
	})
}

func TestRedTeamTypes_5_PhysicsAndSymbolicSemantics(t *testing.T) {
	bin := buildNoetherBin(t)
	tmp := t.TempDir()

	t.Run("accept/poisson_dims_direct", func(t *testing.T) {
		dL := dim.BaseSI(dim.L)
		dM := dim.BaseSI(dim.M)
		dT := dim.BaseSI(dim.T)
		dP := dM.Add(dL).Sub(dT)
		dE := dM.Add(dL.Scale(big.NewRat(2, 1))).Sub(dT.Scale(big.NewRat(2, 1)))
		if _, err := types.CheckPoissonDims(dE, dP, []dim.Vec{dL, dL}, []dim.Vec{dP, dT}); err == nil {
			t.Errorf("expected CheckPoissonDims to reject mismatched action dims")
		}
		if _, err := types.CheckPoissonDims(dE, dP, []dim.Vec{dL}, []dim.Vec{dP, dP}); err == nil {
			t.Errorf("expected CheckPoissonDims to reject mismatched lengths")
		}
		if _, err := types.CheckPoissonDims(dE, dP, nil, nil); err == nil {
			t.Errorf("expected CheckPoissonDims to reject empty qs/ps")
		}
	})

	t.Run("finding/poisson_noncanonical_and_dims", func(t *testing.T) {
		q := sym.Var("q")
		p := sym.Var("p")
		resDup, err := sym.Poisson(q, p, []string{"q", "q"}, []string{"p", "p"})
		t.Logf("FINDING [MEDIUM] sym.Poisson(q,p,[q,q],[p,p])=%v (err=%v; expected error, got 2)", resDup, err)
		resSelf, err2 := sym.Poisson(q, p, []string{"q"}, []string{"q"})
		t.Logf("FINDING [LOW] sym.Poisson(q,p,[q],[q])=%v (err=%v; non-canonical overlap allowed)", resSelf, err2)

		src := "sym q: Qty[m]\nsym p: Qty[s]\nsym r: Qty[kg]\nsym pr: Qty[m]\nprintln(poisson(q, p, [q, r], [p, pr]))\n"
		cres, cdiags := runNoeCheck(t, bin, tmp, "poisson_bad_dims.noe", src)
		rres := runNoeRun(t, bin, tmp, "poisson_bad_dims_r.noe", src)
		t.Logf("FINDING [MEDIUM] poisson mismatched Qty[Sym] action dims: check exit=%d diags=[%s] | run exit=%d stdout=%q",
			cres.exitCode, diagCodes(cdiags), rres.exitCode, strings.TrimSpace(rres.stdout))
	})

	t.Run("mechanics/legendre_el_hamilton", func(t *testing.T) {
		q := sym.Var("q")
		qd := sym.Var("qd")
		if _, err := sym.Legendre(qd, []string{"q"}, []string{"qd"}, []string{"p"}); err == nil {
			t.Errorf("expected Legendre to reject singular L=qd")
		}
		if _, err := sym.Legendre(sym.Pow(qd, sym.ConstInt(3)), []string{"q"}, []string{"qd"}, []string{"p"}); err == nil {
			t.Errorf("expected Legendre to reject non-quadratic L=qd^3")
		}
		elDup, errEL := sym.EulerLagrange(sym.Sub(sym.Pow(qd, sym.ConstInt(2)), sym.Pow(q, sym.ConstInt(2))), []string{"q", "q"}, []string{"qd", "qd"})
		t.Logf("FINDING [LOW] sym.EulerLagrange duplicate coords: eqs=%v err=%v", elDup, errEL)
		hqd, hpd, errH := sym.HamiltonEqs(sym.Add(sym.Pow(sym.Var("p"), sym.ConstInt(2)), sym.Pow(q, sym.ConstInt(2))), []string{"q", "q"}, []string{"p", "p"})
		t.Logf("FINDING [LOW] sym.HamiltonEqs duplicate coords: qd=%v pd=%v err=%v", hqd, hpd, errH)
	})

	t.Run("buckingham_pi_edges", func(t *testing.T) {
		if _, err := dim.BuckinghamPi(nil, nil); err == nil {
			t.Errorf("expected BuckinghamPi to reject empty input")
		}
		resDup, errDup := dim.BuckinghamPi([]string{"x", "x"}, []dim.Vec{dim.BaseSI(dim.L), dim.BaseSI(dim.L)})
		t.Logf("FINDING [LOW] dim.BuckinghamPi duplicate names [x,x]: %+v err=%v", resDup, errDup)
		resDimless, errDimless := dim.BuckinghamPi([]string{"a", "b"}, []dim.Vec{dim.Dimensionless(), dim.Dimensionless()})
		t.Logf("BuckinghamPi all-dimensionless: %+v err=%v", resDimless, errDimless)

		srcZero := "let pi_z = buckingham_pi(#{ a: 0 [m], b: 1 [m], c: 2 [m^2] })\nprintln(pi_z.formatted, verify_cert(pi_z.cert))\n"
		rz := runNoeRun(t, bin, tmp, "bpi_zero.noe", srcZero)
		t.Logf("BuckinghamPi zero+dep: run exit=%d stdout=%q", rz.exitCode, strings.TrimSpace(rz.stdout))

		obl := &kernel.Obligation{
			ID:     "dup_bpi",
			Status: kernel.StatusProved,
			Rule:   kernel.RuleBuckinghamPi,
			Evidence: kernel.MustMarshalEvidence(kernel.BuckinghamPiEvidence{
				Names:   []string{"x", "x"},
				Dims:    []string{"L", "L"},
				Vectors: [][]string{{"1", "-1"}},
			}),
		}
		t.Logf("FINDING [LOW] kernel.VerifyObligation duplicate BuckinghamPi names: err=%v", kernel.VerifyObligation(obl))
	})
}
