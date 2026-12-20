package tests

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"noether/internal/diag"
	"noether/internal/drat"
	"noether/internal/kernel"
	"noether/internal/sat/rup"
)

func rtV3Span() diag.Span {
	return diag.Span{File: "redteam_v3_tcb.noe", Line: 1, Col: 1, EndCol: 1}
}

func rtSafeParseDIMACS(src string, opts drat.Options) (nv int, cs [][]int32, err error, panicked bool, panicVal any) {
	defer func() {
		if r := recover(); r != nil {
			panicked = true
			panicVal = r
		}
	}()
	nv, cs, err = drat.ParseDIMACS(strings.NewReader(src), opts)
	return
}

func rtSafeParseDRAT(src string, nv int, opts drat.Options) (steps []drat.Step, err error, panicked bool, panicVal any) {
	defer func() {
		if r := recover(); r != nil {
			panicked = true
			panicVal = r
		}
	}()
	steps, err = drat.ParseDRAT(strings.NewReader(src), nv, opts)
	return
}

func rtSafeVerifyDRAT(nv int, orig [][]int32, steps []drat.Step, opts drat.Options) (res drat.VerifyResult, err error, panicked bool, panicVal any) {
	defer func() {
		if r := recover(); r != nil {
			panicked = true
			panicVal = r
		}
	}()
	res, err = drat.Verify(nv, orig, steps, opts)
	return
}

func rtSafeVerifyModelDRAT(nv int, orig [][]int32, model []bool) (err error, panicked bool, panicVal any) {
	defer func() {
		if r := recover(); r != nil {
			panicked = true
			panicVal = r
		}
	}()
	err = drat.VerifyModel(nv, orig, model)
	return
}

func rtRunVerifyCLI(t *testing.T, bin string, args ...string) (exitCode int, stdout, stderr string) {
	t.Helper()
	cmd := exec.Command(bin, args...)
	var outBuf, errBuf bytes.Buffer
	cmd.Stdout = &outBuf
	cmd.Stderr = &errBuf
	err := cmd.Run()
	if err != nil {
		if ee, ok := err.(*exec.ExitError); ok {
			exitCode = ee.ExitCode()
		} else {
			t.Fatalf("exec %s %v failed unexpectedly: %v", bin, args, err)
		}
	}
	return exitCode, outBuf.String(), errBuf.String()
}

// ============================================================================
// 1. Red-team internal/drat/
// ============================================================================

func TestRedTeamV3TCB_DRAT(t *testing.T) {
	t.Run("MalformedDIMACSHeaders", func(t *testing.T) {
		shortHeaders := []struct {
			name string
			src  string
		}{
			{"bare_p", "p\n"},
			{"p_cnf_only", "p cnf\n"},
			{"p_cnf_missing_clauses", "p cnf 2\n"},
			{"p_with_spaces", "  p   cnf   1  \n"},
		}
		for _, tc := range shortHeaders {
			_, _, err, panicked, pval := rtSafeParseDIMACS(tc.src, drat.Options{})
			if panicked {
				t.Logf("[CONFIRMED BUG] [HIGH] internal/drat/drat.go:24-25 ParseDIMACS(%q) PANICS before checking len(f)!=4: %v", tc.src, pval)
			} else if err == nil {
				t.Errorf("ParseDIMACS(%q) should fail, got nil error", tc.src)
			} else {
				t.Logf("BLOCKED %s: %v", tc.name, err)
			}
		}

		badHeaders := []struct {
			name string
			src  string
		}{
			{"extra_field", "p cnf 1 1 9\n1 0\n"},
			{"wrong_fmt", "p sat 1 1\n1 0\n"},
			{"dup_header", "p cnf 1 1\np cnf 1 1\n1 0\n"},
			{"missing_header", "1 0\n"},
			{"neg_vars", "p cnf -1 1\n0\n"},
			{"neg_clauses", "p cnf 1 -1\n0\n"},
			{"huge_vars", "p cnf 1000001 0\n"},
			{"huge_clauses", "p cnf 1 10000001\n"},
			{"int64_overflow_vars", "p cnf 9223372036854775808 0\n"},
			{"clause_before_header", "1 0\np cnf 1 1\n"},
			{"percent_mid_clause", "p cnf 1 1\n1 % 0\n"},
			{"unclosed_clause", "p cnf 1 1\n1\n"},
			{"lit_out_of_range", "p cnf 1 1\n2 0\n"},
			{"neg_lit_out_of_range", "p cnf 1 1\n-2 0\n"},
			{"int64_min_lit", "p cnf 1 1\n-9223372036854775808 0\n"},
			{"non_int_tok", "p cnf 1 1\nabc 0\n"},
		}
		for _, tc := range badHeaders {
			_, _, err, panicked, pval := rtSafeParseDIMACS(tc.src, drat.Options{})
			if panicked {
				t.Errorf("UNEXPECTED PANIC on %s (%q): %v", tc.name, tc.src, pval)
			} else if err == nil {
				t.Errorf("ParseDIMACS %s (%q) unexpectedly accepted", tc.name, tc.src)
			} else {
				t.Logf("BLOCKED %s: %v", tc.name, err)
			}
		}

		// Declared clause count mismatch check.
		_, cs, err, panicked, _ := rtSafeParseDIMACS("p cnf 1 5\n1 0\n", drat.Options{})
		if panicked {
			t.Fatalf("unexpected panic on clause count mismatch")
		}
		if err == nil {
			t.Logf("[CONFIRMED FINDING] [LOW] internal/drat/drat.go:24-29 ParseDIMACS ignores declared clause count c=5 (parsed %d clauses)", len(cs))
		} else {
			t.Logf("BLOCKED clause_count_mismatch: %v", err)
		}
	})

	t.Run("MalformedDRAT", func(t *testing.T) {
		badDRAT := []struct {
			name string
			nv   int
			src  string
		}{
			{"double_d", 2, "d d 1 0\n"},
			{"d_mid_clause", 2, "1 d 2 0\n"},
			{"d_no_zero", 2, "d 1\n"},
			{"unclosed_add", 2, "1 2\n"},
			{"lit_oob", 2, "3 0\n"},
			{"neg_lit_oob", 2, "-3 0\n"},
			{"int64_min", 2, "-9223372036854775808 0\n"},
			{"garbage_tok", 2, "0\ngarbage\n"},
			{"percent_tok", 2, "%\n"},
			{"dimacs_header_in_drat", 2, "p cnf 2 0\n0\n"},
			{"neg_numvars", -1, "0\n"},
			{"huge_numvars", 1_000_001, "0\n"},
		}
		for _, tc := range badDRAT {
			_, err, panicked, pval := rtSafeParseDRAT(tc.src, tc.nv, drat.Options{})
			if panicked {
				t.Errorf("UNEXPECTED PANIC on DRAT %s: %v", tc.name, pval)
			} else if err == nil {
				t.Errorf("ParseDRAT %s (%q) unexpectedly accepted", tc.name, tc.src)
			} else {
				t.Logf("BLOCKED drat/%s: %v", tc.name, err)
			}
		}

		// Trailing valid/unsound step after terminal 0 in ParseDRAT + Verify.
		orig := [][]int32{{0}, {1}} // x1, ~x1
		steps, err, _, _ := rtSafeParseDRAT("0\n1 0\n", 1, drat.Options{})
		if err != nil {
			t.Fatalf("ParseDRAT trailing clause after 0: %v", err)
		}
		// After deriving empty clause 0, formula is dead so adding `1 0` is RUP and emptyNet remains 1.
		// Verify deleting the final empty clause IS rejected:
		delEmpty, err, _, _ := rtSafeParseDRAT("0\nd 0\n", 1, drat.Options{})
		if err != nil {
			t.Fatalf("ParseDRAT d 0: %v", err)
		}
		if _, err, panicked, _ := rtSafeVerifyDRAT(1, orig, delEmpty, drat.Options{}); panicked || err == nil {
			t.Errorf("Verify should reject deleting terminal empty clause (panicked=%v err=%v)", panicked, err)
		} else {
			t.Logf("BLOCKED delete_terminal_empty_clause: %v", err)
		}
		// Missing terminal empty clause.
		noEmpty, err, _, _ := rtSafeParseDRAT("1 0\n", 1, drat.Options{})
		if err != nil {
			t.Fatalf("ParseDRAT noEmpty: %v", err)
		}
		if _, err, panicked, _ := rtSafeVerifyDRAT(1, orig, noEmpty, drat.Options{}); panicked || err == nil {
			t.Errorf("Verify should reject missing terminal empty clause (panicked=%v err=%v)", panicked, err)
		} else {
			t.Logf("BLOCKED missing_terminal_empty_clause: %v", err)
		}
		_ = steps
		// Orig contains empty clause, proof omits explicit 0.
		if _, err, panicked, _ := rtSafeVerifyDRAT(1, [][]int32{{}}, nil, drat.Options{}); panicked || err == nil {
			t.Errorf("Verify should reject empty proof even when orig has [] (panicked=%v err=%v)", panicked, err)
		} else {
			t.Logf("BLOCKED orig_empty_proof_empty: %v", err)
		}
		// Trailing garbage after 0 is rejected by ParseDRAT.
		if _, err, _, _ := rtSafeParseDRAT("0\njunk\n", 1, drat.Options{}); err == nil {
			t.Errorf("ParseDRAT should reject trailing garbage after 0")
		} else {
			t.Logf("BLOCKED trailing_garbage_after_0: %v", err)
		}
	})

	t.Run("Deletions", func(t *testing.T) {
		// Delete non-existent clause (strict mode).
		orig := [][]int32{{0}, {1}}
		steps := []drat.Step{{Delete: true, Clause: []int32{2}}, {Clause: nil}}
		if _, err, _, _ := rtSafeVerifyDRAT(2, orig, steps, drat.Options{}); err == nil {
			t.Errorf("strict mode accepted dangling delete")
		} else {
			t.Logf("BLOCKED dangling_delete_strict: %v", err)
		}

		// Delete last copy of a needed unit clause (x1) — then 0 is no longer RUP!
		stepsDelUnit := []drat.Step{{Delete: true, Clause: []int32{0}}, {Clause: nil}}
		if _, err, _, _ := rtSafeVerifyDRAT(1, orig, stepsDelUnit, drat.Options{}); err == nil {
			t.Errorf("accepted empty clause after deleting last copy of needed unit")
		} else {
			t.Logf("BLOCKED delete_last_copy_needed_unit: %v", err)
		}

		// Delete a clause twice when only 1 copy exists (strict mode).
		origDup := [][]int32{{0}, {0}, {1}}
		// Deleting once keeps 1 copy so 0 is still valid!
		oneDel, _, _, _ := rtSafeParseDRAT("d 1 0\n0\n", 1, drat.Options{})
		if res, err, panicked, _ := rtSafeVerifyDRAT(1, origDup, oneDel, drat.Options{}); panicked || err != nil || !res.Valid {
			t.Errorf("deleting 1 of 2 copies should remain valid: panicked=%v err=%v", panicked, err)
		} else {
			t.Logf("OK dup_delete_one_of_two: valid (del=%d)", res.DelSteps)
		}
		// Deleting twice removes both copies -> 0 fails!
		twoDel, _, _, _ := rtSafeParseDRAT("d 1 0\nd 1 0\n0\n", 1, drat.Options{})
		if _, err, _, _ := rtSafeVerifyDRAT(1, origDup, twoDel, drat.Options{}); err == nil {
			t.Errorf("deleting both copies of unit clause should make 0 fail")
		} else {
			t.Logf("BLOCKED dup_delete_both_copies: %v", err)
		}
		// Deleting 3 times with AllowDanglingDelete still leaves 0 unprovable!
		threeDel, _, _, _ := rtSafeParseDRAT("d 1 0\nd 1 0\nd 1 0\n0\n", 1, drat.Options{AllowDanglingDelete: true})
		if _, err, _, _ := rtSafeVerifyDRAT(1, origDup, threeDel, drat.Options{AllowDanglingDelete: true}); err == nil {
			t.Errorf("deleting all copies with AllowDanglingDelete should still fail 0")
		} else {
			t.Logf("BLOCKED triple_delete_allow_dangling: %v", err)
		}
		// Delete missing empty clause with strict mode.
		delMissingEmpty := []drat.Step{{Delete: true, Clause: nil}, {Clause: nil}}
		if _, err, _, _ := rtSafeVerifyDRAT(1, orig, delMissingEmpty, drat.Options{}); err == nil {
			t.Errorf("strict mode accepted deleting missing empty clause")
		} else {
			t.Logf("BLOCKED delete_missing_empty_strict: %v", err)
		}
	})

	t.Run("UnsoundRATClaims", func(t *testing.T) {
		// 1. Pivot x0 appears negatively in (~x0 v x1), NOT blocked by (x0 v ~x3).
		orig1 := [][]int32{{1, 2}, {0, 4}} // (~x0 v x1), (x0 v x2)
		// Adding (x0 v ~x3) has pivot x0; occ[~x0] has (~x0 v x1), resolvent (x1 v ~x3) not RUP (x2 doesn't conflict x1).
		bad1 := []drat.Step{{Clause: []int32{0, 7}}, {Clause: nil}}
		if _, err, _, _ := rtSafeVerifyDRAT(4, orig1, bad1, drat.Options{}); err == nil {
			t.Errorf("accepted unsound RAT claim (unblocked occ[~p])")
		} else if !strings.Contains(err.Error(), "not RUP/RAT") {
			t.Errorf("expected step 0 not RUP/RAT rejection, got: %v", err)
		} else {
			t.Logf("BLOCKED unsound_rat_unblocked: %v", err)
		}

		// 2. Claiming RAT on empty clause 0 when formula is SAT.
		satOrig := [][]int32{{0, 2}, {1, 3}} // (x0 v x1), (~x0 v ~x1)
		if _, err, _, _ := rtSafeVerifyDRAT(2, satOrig, []drat.Step{{Clause: nil}}, drat.Options{}); err == nil {
			t.Errorf("accepted empty clause on SAT formula")
		} else {
			t.Logf("BLOCKED rat_on_empty_clause: %v", err)
		}

		// 3. Pivot ~p in unit clause [~p] while attempting RAT on [p, q].
		origUnitNeg := [][]int32{{1}} // (~x0)
		badUnitNeg := []drat.Step{{Clause: []int32{0, 2}}, {Clause: nil}}
		if _, err, _, _ := rtSafeVerifyDRAT(2, origUnitNeg, badUnitNeg, drat.Options{}); err == nil {
			t.Errorf("accepted unsound RAT+empty against unit ~p")
		} else {
			t.Logf("BLOCKED unsound_rat_unit_neg_pivot: %v", err)
		}

		// 4. Pivot order mismatch: (x0 v ~x1) is NOT RAT on x0 in {(~x0 v x2), (x1 v x0)}
		// because (~x0 v x2) is unblocked (and (x1 v x0) contains x0 positively, not ~x0).
		// On the other hand, (~x1 v x0) IS RAT on ~x1 only if all clauses containing x1 are blocked/RUP.
		origOrder := [][]int32{{1, 4}, {0, 2}}
		badOrder := []drat.Step{{Clause: []int32{0, 3}}, {Clause: nil}}
		if _, err, _, _ := rtSafeVerifyDRAT(3, origOrder, badOrder, drat.Options{}); err == nil {
			t.Errorf("accepted unsound RAT claim (pivot ordering)")
		} else {
			t.Logf("BLOCKED unsound_rat_pivot_order: %v", err)
		}

		// 5. Same literal polarity in resolvent (x1 in both C and D does NOT form tautology!).
		origSamePol := [][]int32{{1, 2, 4}, {0, 3}} // (~x0 v x1 v x2), (x0 v ~x1)
		badSamePol := []drat.Step{{Clause: []int32{0, 2}}, {Clause: nil}}
		if _, err, _, _ := rtSafeVerifyDRAT(3, origSamePol, badSamePol, drat.Options{}); err == nil {
			t.Errorf("accepted unsound RAT claim (same-polarity non-tautology)")
		} else {
			t.Logf("BLOCKED unsound_rat_same_polarity: %v", err)
		}

		// 6. Valid non-trivial RAT step + RUP refutation sanity check:
		// Formula: (x0 v x1), (~x0 v x1), (~x1 v x2), (~x1 v ~x2).
		// Note: x1 is forced true by resolution? No, BCP alone does NOT find a conflict yet!
		// Adding (x3 v x0) uses fresh pivot x3 (occ[~x3] empty) -> must go through RAT branch (RATSteps==1).
		// Then 1 (unit x1) -> RUP (wait: from ~x1, (x0 v x1) forces x0, (~x0 v x1) conflicts!) -> then 0 is RUP.
		validOrig := [][]int32{{0, 2}, {1, 2}, {3, 4}, {3, 5}} // (x0 v x1), (~x0 v x1), (~x1 v x2), (~x1 v ~x2)
		validSteps := []drat.Step{{Clause: []int32{6, 8}}, {Clause: []int32{2}}, {Clause: nil}}
		if res, err, panicked, _ := rtSafeVerifyDRAT(5, validOrig, validSteps, drat.Options{}); panicked || err != nil || !res.Valid || res.RATSteps != 1 {
			t.Errorf("valid RAT step failed: panicked=%v err=%v res=%+v", panicked, err, res)
		} else {
			t.Logf("OK valid_rat_sanity: rup=%d rat=%d", res.RUPSteps, res.RATSteps)
		}
	})

	t.Run("BoundsDupTautAndDoS", func(t *testing.T) {
		// Duplicate literals & tautologies.
		orig := [][]int32{{0, 0}, {1, 1}, {2, 3}}
		steps := []drat.Step{
			{Delete: true, Clause: []int32{4, 5}}, // tautology delete ignored
			{Clause: []int32{2, 3}},               // tautology add ignored
			{Clause: nil},
		}
		if res, err, panicked, _ := rtSafeVerifyDRAT(3, orig, steps, drat.Options{}); panicked || err != nil || !res.Valid {
			t.Errorf("dup/taut handling failed: panicked=%v err=%v res=%+v", panicked, err, res)
		}

		// Negative, OOB, and int32-overflow literals directly passed to Verify / VerifyModel.
		for name, lit := range map[string]int32{
			"neg_one":   -1,
			"oob_var":   2, // numVars=1
			"int32_max": 0x7fffffff,
			"int32_min": -0x80000000,
		} {
			if _, err, panicked, _ := rtSafeVerifyDRAT(1, [][]int32{{lit}}, []drat.Step{{Clause: nil}}, drat.Options{}); panicked || err == nil {
				t.Errorf("Verify should reject %s lit=%d (panicked=%v err=%v)", name, lit, panicked, err)
			} else {
				t.Logf("BLOCKED verify_lit_%s: %v", name, err)
			}
			if err, panicked, _ := rtSafeVerifyModelDRAT(1, [][]int32{{lit}}, []bool{true}); panicked || err == nil {
				t.Errorf("VerifyModel should reject %s lit=%d (panicked=%v err=%v)", name, lit, panicked, err)
			} else {
				t.Logf("BLOCKED verifymodel_lit_%s: %v", name, err)
			}
		}

		// MaxPropSteps limit.
		chainOrig := make([][]int32, 0, 40)
		chainOrig = append(chainOrig, []int32{0}) // x0
		for i := 0; i < 30; i++ {
			// (~x_i v x_{i+1})
			chainOrig = append(chainOrig, []int32{int32(2*i + 1), int32(2 * (i + 1))})
		}
		chainOrig = append(chainOrig, []int32{int32(2*30 + 1)}) // ~x30
		if _, err, panicked, _ := rtSafeVerifyDRAT(31, chainOrig, []drat.Step{{Clause: nil}}, drat.Options{MaxPropSteps: 5}); panicked || err == nil {
			t.Errorf("MaxPropSteps=5 should fail (panicked=%v err=%v)", panicked, err)
		} else {
			t.Logf("BLOCKED max_prop_steps: %v", err)
		}

		// Expired deadline.
		if _, err, panicked, _ := rtSafeVerifyDRAT(31, chainOrig, []drat.Step{{Clause: nil}}, drat.Options{Deadline: time.Now().Add(-time.Second)}); panicked || err == nil {
			t.Errorf("expired Deadline should fail (panicked=%v err=%v)", panicked, err)
		} else {
			t.Logf("BLOCKED expired_deadline: %v", err)
		}

		// MaxVars / MaxClauses / MaxSteps.
		if _, err, _, _ := rtSafeVerifyDRAT(5, orig, []drat.Step{{Clause: nil}}, drat.Options{MaxVars: 2}); err == nil {
			t.Errorf("MaxVars=2 should reject numVars=5")
		}
		if _, err, _, _ := rtSafeVerifyDRAT(3, orig, []drat.Step{{Clause: nil}}, drat.Options{MaxClauses: 1}); err == nil {
			t.Errorf("MaxClauses=1 should reject len(orig)=3")
		}
		if _, err, _, _ := rtSafeVerifyDRAT(3, orig, []drat.Step{{Clause: nil}, {Clause: nil}}, drat.Options{MaxSteps: 1}); err == nil {
			t.Errorf("MaxSteps=1 should reject len(steps)=2")
		}
	})
}

// ============================================================================
// 2. Red-team bin/noether-verify CLI
// ============================================================================

func TestRedTeamV3TCB_NoetherVerifyCLI(t *testing.T) {
	root := v3RepoRoot(t)
	bin := v3EnsureBinary(t, root, "noether-verify", "./cmd/noether-verify")
	tmp := t.TempDir()

	// 2a. --tcb-info matches sha256sum bin/noether-verify.
	binBytes, err := os.ReadFile(bin)
	if err != nil {
		t.Fatalf("read %s: %v", bin, err)
	}
	wantSum := sha256.Sum256(binBytes)
	wantHex := hex.EncodeToString(wantSum[:])

	code, stdout, stderr := rtRunVerifyCLI(t, bin, "--tcb-info", "--json")
	if code != 0 {
		t.Fatalf("--tcb-info --json exited %d: stderr=%s", code, stderr)
	}
	var tcb struct {
		Mode         string   `json:"mode"`
		SHA256       string   `json:"sha256"`
		ExternalDeps int      `json:"external_deps"`
		ZeroExtDeps  bool     `json:"zero_external_deps"`
		Packages     []string `json:"packages"`
	}
	if err := json.Unmarshal([]byte(stdout), &tcb); err != nil {
		t.Fatalf("invalid --tcb-info JSON: %v\n%s", err, stdout)
	}
	if tcb.SHA256 != wantHex || !tcb.ZeroExtDeps || tcb.ExternalDeps != 0 {
		t.Fatalf("--tcb-info mismatch: got %+v want sha256=%s", tcb, wantHex)
	}
	t.Logf("OK tcb-info sha256=%s pkgs=%d", tcb.SHA256, len(tcb.Packages))

	// Helper to write files.
	wf := func(name, content string) string {
		p := filepath.Join(tmp, name)
		if err := os.WriteFile(p, []byte(content), 0o644); err != nil {
			t.Fatal(err)
		}
		return p
	}

	// Build a valid cert/v1.
	reflOK, _ := kernel.NewObligation("o1", rtV3Span(), kernel.StatusProved, kernel.RuleRefl, "x == x", kernel.ReflEvidence{Expr: "x"})
	validCert := kernel.FinalizeCert(strings.Repeat("a", 64), []kernel.Obligation{reflOK})
	validCertBytes, _ := kernel.MarshalCert(validCert)
	validCertPath := wf("valid.cert.json", string(validCertBytes))

	if code, _, stderr := rtRunVerifyCLI(t, bin, "--cert", validCertPath); code != 0 {
		t.Fatalf("valid cert rejected (code=%d): %s", code, stderr)
	}

	// Forged certs.
	// (1) bad digest
	badDigestCert := *validCert
	dBytes := []byte(badDigestCert.KernelDigestSHA256)
	if dBytes[0] == '0' {
		dBytes[0] = '1'
	} else {
		dBytes[0] = '0'
	}
	badDigestCert.KernelDigestSHA256 = string(dBytes)
	b, _ := kernel.MarshalCert(&badDigestCert)
	badDigestPath := wf("bad_digest.cert.json", string(b))
	if code, _, _ := rtRunVerifyCLI(t, bin, "--cert", badDigestPath); code == 0 {
		t.Errorf("CLI accepted cert with flipped digest")
	} else {
		t.Logf("BLOCKED cli_cert_bad_digest (exit=%d)", code)
	}

	// (2) digest-valid semantic forgery (PolyEq x == x+1)
	badPoly, _ := kernel.NewObligation("pe-bad", rtV3Span(), kernel.StatusProved, kernel.RulePolyEq, "x == x + 1", kernel.PolyEqEvidence{LHS: "x", RHS: "x + 1"})
	badPolyCert := kernel.FinalizeCert("", []kernel.Obligation{badPoly})
	b, _ = kernel.MarshalCert(badPolyCert)
	badPolyPath := wf("bad_poly.cert.json", string(b))
	if code, _, _ := rtRunVerifyCLI(t, bin, "--cert", badPolyPath); code == 0 {
		t.Errorf("CLI accepted digest-valid semantic forgery PolyEq")
	} else {
		t.Logf("BLOCKED cli_cert_semantic_forgery (exit=%d)", code)
	}

	// (3) cert/v1 smuggling a v2 rule (top-level & nested)
	v2Sub, _ := kernel.NewObligation("gb", rtV3Span(), kernel.StatusProved, kernel.RuleGrobnerIdeal, "x in <x>", kernel.GrobnerIdealEvidence{
		Target: "x", Gens: []string{"x"}, Cofactors: []string{"1"}, Vars: []string{"x"},
	})
	v1SmuggleTop := kernel.FinalizeCert("", []kernel.Obligation{v2Sub})
	b, _ = kernel.MarshalCert(v1SmuggleTop)
	if code, _, _ := rtRunVerifyCLI(t, bin, "--cert", wf("smuggle_top.cert.json", string(b))); code == 0 {
		t.Errorf("CLI accepted cert/v1 smuggling top-level v2 rule")
	} else {
		t.Logf("BLOCKED cli_cert_v1_smuggle_top_v2 (exit=%d)", code)
	}
	symWrap, _ := kernel.NewObligation("sym", rtV3Span(), kernel.StatusProved, kernel.RuleSym, "x in <x>", nil, v2Sub)
	v1SmuggleNested := kernel.FinalizeCert("", []kernel.Obligation{symWrap})
	b, _ = kernel.MarshalCert(v1SmuggleNested)
	if code, _, _ := rtRunVerifyCLI(t, bin, "--cert", wf("smuggle_nested.cert.json", string(b))); code == 0 {
		t.Errorf("CLI accepted cert/v1 smuggling nested v2 rule")
	} else {
		t.Logf("BLOCKED cli_cert_v1_smuggle_nested_v2 (exit=%d)", code)
	}

	// (4) malformed JSON / trailing token / duplicate key
	for name, payload := range map[string]string{
		"trailing": string(validCertBytes) + " {}",
		"dup_key":  strings.Replace(string(validCertBytes), `"lang": "noether",`, `"lang": "noether", "Lang": "noether",`, 1),
		"trunc":    string(validCertBytes[:len(validCertBytes)/2]),
	} {
		if code, _, _ := rtRunVerifyCLI(t, bin, "--cert", wf(name+".cert.json", payload)); code == 0 {
			t.Errorf("CLI accepted malformed cert %s", name)
		} else {
			t.Logf("BLOCKED cli_cert_%s (exit=%d)", name, code)
		}
	}

	// 2b. Forged .drat proofs + malformed DIMACS via CLI.
	unsatCNF := wf("unsat.cnf", "p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n")
	validDRAT := wf("unsat.drat", "2 0\n0\n")
	if code, _, stderr := rtRunVerifyCLI(t, bin, "--dimacs", unsatCNF, "--drat", validDRAT); code != 0 {
		t.Fatalf("valid DRAT rejected (code=%d): %s", code, stderr)
	}
	nonSymCNF := wf("nonsym.cnf", "p cnf 3 3\n1 2 0\n-1 2 0\n-2 3 0\n")
	for name, content := range map[string]string{
		"drop_last_0":    "2 0\n",
		"drop_lemma":     "0\n",
		"tamper_literal": "-2 0\n0\n",
		"unsound_delete": "d 1 2 0\n2 0\n0\n",
		"dangling_del":   "d 1 0\n2 0\n0\n",
	} {
		cnf := unsatCNF
		if name == "tamper_literal" {
			cnf = nonSymCNF
		}
		if code, _, _ := rtRunVerifyCLI(t, bin, "--dimacs", cnf, "--drat", wf(name+".drat", content)); code == 0 {
			t.Errorf("CLI accepted forged DRAT %s", name)
		} else {
			t.Logf("BLOCKED cli_drat_%s (exit=%d)", name, code)
		}
	}
	// Short DIMACS header via CLI -> check if Go panics with stack trace!
	shortCNF := wf("short.cnf", "p cnf 2\n")
	code, _, stderr = rtRunVerifyCLI(t, bin, "--dimacs", shortCNF, "--drat", validDRAT)
	if strings.Contains(stderr, "panic:") || code == 2 {
		t.Logf("[CONFIRMED BUG] [HIGH] bin/noether-verify --dimacs short.cnf CRASHES with panic (exit=%d): %.120s", code, strings.TrimSpace(stderr))
	} else if code != 0 {
		t.Logf("BLOCKED cli_short_dimacs (exit=%d)", code)
	}

	// 2c. Forged .model.json.
	satCNF := wf("sat.cnf", "p cnf 2 2\n1 2 0\n-1 -2 0\n")
	validModel := wf("sat.model.json", "[true, false]\n")
	if code, _, stderr := rtRunVerifyCLI(t, bin, "--dimacs", satCNF, "--model", validModel); code != 0 {
		t.Fatalf("valid model rejected (code=%d): %s", code, stderr)
	}
	for name, content := range map[string]string{
		"flip_bit":   "[true, true]\n",
		"truncate":   "[true]\n",
		"extra_var":  "[true, false, true]\n",
		"bad_json":   "[true, false\n",
		"dup_lit":    "[1, -1]\n",
		"dup_key":    `{"model":[true,false],"Model":[true,false]}`,
		"wrong_case": `{"Model":[true,false]}`,
		"trailing":   "[true, false] []",
		"null_wrap":  `{"model": null}`,
	} {
		if code, _, _ := rtRunVerifyCLI(t, bin, "--dimacs", satCNF, "--model", wf(name+".model.json", content)); code == 0 {
			t.Errorf("CLI accepted forged model %s", name)
		} else {
			t.Logf("BLOCKED cli_model_%s (exit=%d)", name, code)
		}
	}
	// Check [null] silent coercion to [false] in parseModelJSON!
	nullArrModel := wf("null_arr.model.json", "[true, null]\n")
	if code, stdout, _ := rtRunVerifyCLI(t, bin, "--dimacs", satCNF, "--model", nullArrModel); code == 0 {
		t.Logf("[CONFIRMED BUG] [MEDIUM] cmd/noether-verify/main.go:392-398 parseModelJSON silently decodes [true, null] as [true, false] and exits 0: %s", strings.TrimSpace(stdout))
	} else {
		t.Logf("BLOCKED cli_model_null_element (exit=%d)", code)
	}
	nullObjModel := wf("null_obj.model.json", `{"model": [true, null]}`)
	if code, stdout, _ := rtRunVerifyCLI(t, bin, "--dimacs", satCNF, "--model", nullObjModel); code == 0 {
		t.Logf(`[CONFIRMED BUG] [MEDIUM] cmd/noether-verify/main.go:392-398 parseModelJSON silently decodes {"model":[true,null]} as [true, false] and exits 0: %s`, strings.TrimSpace(stdout))
	} else {
		t.Logf("BLOCKED cli_model_null_obj_element (exit=%d)", code)
	}

	// 2d. --batch with 1 poisoned artifact among valid ones (dir + manifest).
	batchDir := filepath.Join(tmp, "batch_poisoned")
	if err := os.MkdirAll(batchDir, 0o755); err != nil {
		t.Fatal(err)
	}
	_ = os.WriteFile(filepath.Join(batchDir, "a.cert.json"), validCertBytes, 0o644)
	badB, _ := kernel.MarshalCert(badPolyCert)
	_ = os.WriteFile(filepath.Join(batchDir, "b.cert.json"), badB, 0o644)
	_ = os.WriteFile(filepath.Join(batchDir, "u.cnf"), []byte("p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n"), 0o644)
	_ = os.WriteFile(filepath.Join(batchDir, "u.drat"), []byte("2 0\n0\n"), 0o644)
	_ = os.WriteFile(filepath.Join(batchDir, "s.cnf"), []byte("p cnf 2 2\n1 2 0\n-1 -2 0\n"), 0o644)
	_ = os.WriteFile(filepath.Join(batchDir, "s.model.json"), []byte("[true, false]\n"), 0o644)

	code, stdout, stderr = rtRunVerifyCLI(t, bin, "--batch", batchDir, "--json")
	if code == 0 {
		t.Errorf("--batch dir with 1 poisoned artifact exited 0!\n%s", stdout)
	}
	var br struct {
		Valid  bool `json:"valid"`
		Total  int  `json:"total"`
		Passed int  `json:"passed"`
		Failed int  `json:"failed"`
	}
	if err := json.Unmarshal([]byte(stdout), &br); err != nil {
		t.Fatalf("bad --batch JSON: %v\n%s\nstderr=%s", err, stdout, stderr)
	}
	if br.Valid || br.Total != 4 || br.Passed != 3 || br.Failed != 1 {
		t.Errorf("unexpected batch report: %+v", br)
	} else {
		t.Logf("BLOCKED batch_dir_poisoned (exit=%d total=%d passed=%d failed=%d)", code, br.Total, br.Passed, br.Failed)
	}

	// Manifest mode with 1 poisoned artifact.
	manifest := wf("manifest.txt", fmt.Sprintf("%s\n%s\n%s %s\n", validCertPath, badDigestPath, unsatCNF, validDRAT))
	code, stdout, _ = rtRunVerifyCLI(t, bin, "--batch", manifest, "--json")
	if code == 0 {
		t.Errorf("--batch manifest with 1 poisoned artifact exited 0!\n%s", stdout)
	} else {
		t.Logf("BLOCKED batch_manifest_poisoned (exit=%d)", code)
	}

	// Orphan .drat dir.
	orphanDir := filepath.Join(tmp, "batch_orphan")
	_ = os.MkdirAll(orphanDir, 0o755)
	_ = os.WriteFile(filepath.Join(orphanDir, "orphan.drat"), []byte("0\n"), 0o644)
	if code, _, _ := rtRunVerifyCLI(t, bin, "--batch", orphanDir); code == 0 {
		t.Errorf("--batch with orphan .drat exited 0")
	} else {
		t.Logf("BLOCKED batch_orphan_drat (exit=%d)", code)
	}

	// Empty batch dir.
	emptyDir := filepath.Join(tmp, "batch_empty")
	_ = os.MkdirAll(emptyDir, 0o755)
	if code, _, _ := rtRunVerifyCLI(t, bin, "--batch", emptyDir); code == 0 {
		t.Errorf("--batch on empty dir exited 0")
	} else {
		t.Logf("BLOCKED batch_empty_dir (exit=%d)", code)
	}

	// Invalid flag combos.
	for name, args := range map[string][]string{
		"no_flags":         {},
		"allow_dang_cert":  {"--cert", validCertPath, "--allow-dangling-delete"},
		"two_modes":        {"--cert", validCertPath, "--tcb-info"},
		"drat_and_model":   {"--dimacs", unsatCNF, "--drat", validDRAT, "--model", validModel},
		"dimacs_only":      {"--dimacs", unsatCNF},
	} {
		if code, _, _ := rtRunVerifyCLI(t, bin, args...); code != 2 {
			t.Errorf("flag combo %s expected exit 2, got %d", name, code)
		} else {
			t.Logf("BLOCKED cli_flags_%s (exit=2)", name)
		}
	}
}

// ============================================================================
// 3. Red-team internal/kernel v3.0 residual bypasses & digest-valid forgeries
// ============================================================================

func TestRedTeamV3TCB_KernelV3(t *testing.T) {
	sp := rtV3Span()

	// Helper: dummy RUP UNSAT proof for {x0}, {~x0} -> [].
	dummyRup := func(id, goal string) kernel.Obligation {
		ob, err := kernel.NewObligation(id, sp, kernel.StatusProved, kernel.RuleSatUnsatRup, goal, kernel.SatUnsatRupEvidence{
			NumVars: 1,
			Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(0, true)}},
			Trace:   []rup.Clause{{}},
		})
		if err != nil {
			t.Fatal(err)
		}
		return ob
	}

	// 1. BmcCert k_induction forged PROVED via unbound SatUnsatRup sub-proofs for FALSE safety claim!
	falseBmc := kernel.BmcCertEvidence{
		Mode:  "k_induction",
		K:     1,
		Init:  "x == 0",
		Trans: "x_next == x + 1",
		Safe:  "x < 0", // FALSE even at step 0 (x == 0 violates x < 0)!
	}
	forgedBmc, _ := kernel.NewObligation("bmc-forge", sp, kernel.StatusProved, kernel.RuleBmcCert, "FALSE: x < 0",
		falseBmc, dummyRup("r1", "base"), dummyRup("r2", "step"), dummyRup("r3", "safe"))
	if err := kernel.Verify(kernel.FinalizeCertV2("", []kernel.Obligation{forgedBmc})); err == nil {
		t.Logf("[CONFIRMED BUG] [HIGH] internal/kernel/verify_v2.go:3623-3627,3831 BmcCert k_induction accepts digest-valid PROVED forgery for FALSE claim (init: x==0, safe: x<0) using dummy SatUnsatRup with keyword-only goals 'base','step','safe'")
	} else {
		t.Logf("BLOCKED bmc_kind_rup_forgery: %v", err)
	}

	// 2. BmcCert k_induction forged PROVED via dummy SmtUnsat whose atom only mentions `x`!
	dummySmt := func(id, goal, atomExpr string) kernel.Obligation {
		ob, err := kernel.NewObligation(id, sp, kernel.StatusProved, kernel.RuleSmtUnsat, goal, kernel.SmtUnsatEvidence{
			NumVars: 1,
			Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(0, true)}},
			Atoms:   []kernel.SmtAtom{{Var: 0, Kind: "lra", Expr: atomExpr}},
			Trace:   []rup.Clause{{}},
		})
		if err != nil {
			t.Fatal(err)
		}
		return ob
	}
	forgedBmcSmt, _ := kernel.NewObligation("bmc-smt-forge", sp, kernel.StatusProved, kernel.RuleBmcCert, "FALSE: x < 0",
		falseBmc,
		dummySmt("s1", "base: x", "x == 0"),
		dummySmt("s2", "step: x", "x == 0"),
		dummySmt("s3", "safe: x", "x == 0"))
	if err := kernel.Verify(kernel.FinalizeCertV2("", []kernel.Obligation{forgedBmcSmt})); err == nil {
		t.Logf("[CONFIRMED BUG] [HIGH] internal/kernel/verify_v2.go:3589-3622,3831 BmcCert k_induction accepts digest-valid PROVED forgery for FALSE claim using dummy SmtUnsat whose sole atom merely mentions variable x (unrelated to clauses [[x0],[~x0]])")
	} else {
		t.Logf("BLOCKED bmc_kind_smt_forgery: %v", err)
	}

	// 3. LoopInvariant forged PROVED via unbound SatUnsatRup AND via PolyEq{x+0, x}!
	falseLoop := kernel.LoopInvariantEvidence{
		Pre:   "x == 0",
		Cond:  "x < 10",
		Trans: "x_next == x + 1",
		Inv:   "x < 0", // FALSE at Pre!
		Post:  "x == 999",
	}
	forgedLoopRup, _ := kernel.NewObligation("li-rup-forge", sp, kernel.StatusProved, kernel.RuleLoopInvariant, "FALSE loop inv",
		falseLoop, dummyRup("lr1", "base"), dummyRup("lr2", "step"), dummyRup("lr3", "post"))
	if err := kernel.Verify(kernel.FinalizeCertV2("", []kernel.Obligation{forgedLoopRup})); err == nil {
		t.Logf("[CONFIRMED BUG] [HIGH] internal/kernel/verify_v2.go:3623-3627,4020 LoopInvariant accepts digest-valid PROVED forgery for FALSE invariant (inv: x<0, post: x==999) using dummy SatUnsatRup with keyword-only goals")
	} else {
		t.Logf("BLOCKED loop_inv_rup_forgery: %v", err)
	}
	polyPlusZero := func(id, goal string) kernel.Obligation {
		ob, _ := kernel.NewObligation(id, sp, kernel.StatusProved, kernel.RulePolyEq, goal, kernel.PolyEqEvidence{LHS: "x + 0", RHS: "x"})
		return ob
	}
	forgedLoopPoly, _ := kernel.NewObligation("li-poly-forge", sp, kernel.StatusProved, kernel.RuleLoopInvariant, "FALSE loop inv",
		falseLoop, polyPlusZero("lp1", "base: x"), polyPlusZero("lp2", "step: x"), polyPlusZero("lp3", "post: x"))
	if err := kernel.Verify(kernel.FinalizeCertV2("", []kernel.Obligation{forgedLoopPoly})); err == nil {
		t.Logf("[CONFIRMED BUG] [HIGH] internal/kernel/verify_v2.go:3657-3679,4020 LoopInvariant accepts digest-valid PROVED forgery using PolyEq(x+0 == x) (bypasses normGoalText equality check)")
	} else {
		t.Logf("BLOCKED loop_inv_poly_plus0_forgery: %v", err)
	}

	// 4. IntervalBound REFUTED bypasses goal domain [2, 4] via unused dummy var y in ev.Vars!
	ivBypass, _ := kernel.NewObligation("iv-mv-bypass", sp, kernel.StatusRefuted, kernel.RuleIntervalBound, "x^2 - 1 >= 0 on [2, 4]",
		kernel.IntervalBoundEvidence{
			Expr:    "x^2 - 1",
			Vars:    []string{"x", "y"},
			Op:      ">=",
			Witness: map[string]string{"x": "1/2", "y": "0"},
		})
	if err := kernel.Verify(kernel.FinalizeCert("", []kernel.Obligation{ivBypass})); err == nil {
		t.Logf("[CONFIRMED BUG] [MEDIUM] internal/kernel/verify.go:1054-1064 IntervalBound REFUTED skips 1D goal domain [2, 4] check when unused dummy var y is added to ev.Vars (witness x=1/2 outside [2,4] accepted)")
	} else {
		t.Logf("BLOCKED interval_refuted_dummy_var_bypass: %v", err)
	}

	// 5. PolyEq PROVED skips goal binding when o.Goal lacks top-level splitEquality match.
	peGoalBypass, _ := kernel.NewObligation("pe-goal", sp, kernel.StatusProved, kernel.RulePolyEq, "Riemann Hypothesis",
		kernel.PolyEqEvidence{LHS: "x", RHS: "x"})
	if err := kernel.Verify(kernel.FinalizeCert("", []kernel.Obligation{peGoalBypass})); err == nil {
		t.Logf("[CONFIRMED BUG] [MEDIUM] internal/kernel/verify.go:705-714 PolyEq PROVED skips goal binding when splitEquality returns false (unrelated false goal accepted)")
	} else {
		t.Logf("BLOCKED polyeq_goal_bypass: %v", err)
	}

	// 6. LinArith PROVED has zero goal binding.
	laGoalBypass, _ := kernel.NewObligation("la-goal", sp, kernel.StatusProved, kernel.RuleLinArith, "1 == 2 (Riemann Hypothesis)",
		kernel.LinArithEvidence{
			A: [][]string{{"1"}, {"-1"}}, B: []string{"0", "-1"}, Strict: []bool{false, false}, FarkasY: []string{"1", "1"},
		})
	if err := kernel.Verify(kernel.FinalizeCert("", []kernel.Obligation{laGoalBypass})); err == nil {
		t.Logf("[CONFIRMED BUG] [MEDIUM] internal/kernel/verify.go:779-861 LinArith PROVED never binds evidence to o.Goal")
	} else {
		t.Logf("BLOCKED linarith_goal_bypass: %v", err)
	}

	// 7. Induction1D silently falls back to baseVal="0" on non-integer `>=` bound.
	indBase := dummyRup("ib", "0 == 0")
	indStep := dummyRup("is", "k == k => k+1 == k+1")
	indOb, _ := kernel.NewObligation("ind-bad", sp, kernel.StatusProved, kernel.RuleInduction1D, "forall n >= foo: n == n",
		kernel.Induction1DEvidence{BaseGoal: "0 == 0", StepGoal: "k == k => k+1 == k+1"}, indBase, indStep)
	if err := kernel.Verify(kernel.FinalizeCert("", []kernel.Obligation{indOb})); err == nil {
		t.Logf("[CONFIRMED BUG] [LOW] internal/kernel/verify.go:1346-1351 Induction1D silently falls back to baseVal='0' for non-int >= bound (and accepts dummy RUP sub-proofs)")
	} else {
		t.Logf("BLOCKED/NOTE induction_bad_ge_bound: %v", err)
	}

	// 8. CheckedSim & PdeMonitor allow unbounded tol = 1e300.
	csTol, _ := kernel.NewObligation("cs-tol", sp, kernel.StatusChecked, kernel.RuleCheckedSim, "energy conserved",
		kernel.CheckedSimEvidence{Method: "rk4", Steps: 1, MaxDH: 1e299, Tol: 1e300})
	if err := kernel.Verify(kernel.FinalizeCert("", []kernel.Obligation{csTol})); err == nil {
		t.Logf("[CONFIRMED BUG] [LOW] internal/kernel/verify.go:1689-1694 CheckedSim allows unbounded tol=1e300 (max_dh=1e299 passes CHECKED)")
	} else {
		t.Logf("BLOCKED checkedsim_huge_tol: %v", err)
	}
	pdeTol, _ := kernel.NewObligation("pde-tol", sp, kernel.StatusChecked, kernel.RulePdeMonitor, "pde stable",
		kernel.PdeMonitorEvidence{Scheme: "fd", CFL: 0.5, CFLLimit: 1.0, MaxDiv: 1e299, NormErr: 1e299, EnergyRatio: 1e299, Tol: 1e300})
	if err := kernel.Verify(kernel.FinalizeCertV2("", []kernel.Obligation{pdeTol})); err == nil {
		t.Logf("[CONFIRMED BUG] [LOW] internal/kernel/verify_v2.go:3492-3506 PdeMonitor allows unbounded tol=1e300 (energy_ratio=1e299 passes CHECKED)")
	} else {
		t.Logf("BLOCKED pdemonitor_huge_tol: %v", err)
	}

	// 9. SmtModel EUF congruence bypass via nested unlisted call f(x), f(y).
	smtNestedCong, _ := kernel.NewObligation("sm-euf-nest", sp, kernel.StatusProved, kernel.RuleSmtModel, "SAT",
		kernel.SmtModelEvidence{
			NumVars:    1,
			Clauses:    []rup.Clause{{rup.Lit(0, false)}},
			Model:      []bool{true},
			EufClasses: [][]string{{"x", "y"}, {"g(f(x))"}, {"g(f(y))"}},
			Atoms:      []kernel.SmtAtom{{Var: 0, Kind: "neq", Expr: "g(f(x)) != g(f(y))"}},
		})
	if err := kernel.Verify(kernel.FinalizeCertV2("", []kernel.Obligation{smtNestedCong})); err == nil {
		t.Logf("[CONFIRMED BUG] [MEDIUM] internal/kernel/verify_v2.go:1167-1216 SmtModel EUF congruence closure misses nested terms f(x),f(y) not listed explicitly in euf_classes (accepts x==y and g(f(x))!=g(f(y)))")
	} else {
		t.Logf("BLOCKED smtmodel_nested_euf_cong: %v", err)
	}

	// 10. Confirm v3.0 #280 fixes stay solid (must be BLOCKED!).
	id2IV := [][]kernel.ComplexIVEntry{
		{{Re: [2]string{"1", "1"}, Im: [2]string{"0", "0"}}, {Re: [2]string{"0", "0"}, Im: [2]string{"0", "0"}}},
		{{Re: [2]string{"0", "0"}, Im: [2]string{"0", "0"}}, {Re: [2]string{"1", "1"}, Im: [2]string{"0", "0"}}},
	}
	qTol, _ := kernel.NewObligation("q-tol", sp, kernel.StatusCertified, kernel.RuleQuantumCert, "I unitary",
		kernel.QuantumCertEvidence{Kind: "unitary", Mode: "ComplexIV", AIv: id2IV, Tol: 1e300, Prec: 64})
	if err := kernel.Verify(kernel.FinalizeCertV2("", []kernel.Obligation{qTol})); err == nil {
		t.Errorf("REGRESSION: QuantumCert tol=1e300 accepted")
	} else {
		t.Logf("BLOCKED quantum_tol_1e300: %v", err)
	}
	gbPh, _ := kernel.NewObligation("gb-ph", sp, kernel.StatusProved, kernel.RuleGrobnerIdeal, "x in <gens>",
		kernel.GrobnerIdealEvidence{Target: "x", Gens: []string{"x"}, Cofactors: []string{"1"}, Vars: []string{"x"}})
	if err := kernel.Verify(kernel.FinalizeCertV2("", []kernel.Obligation{gbPh})); err == nil {
		t.Errorf("REGRESSION: GrobnerIdeal <gens> placeholder accepted")
	} else {
		t.Logf("BLOCKED grobner_gens_placeholder: %v", err)
	}
	dup1, _ := kernel.NewObligation("same-id", sp, kernel.StatusProved, kernel.RuleRefl, "x == x", kernel.ReflEvidence{Expr: "x"})
	dup2, _ := kernel.NewObligation("same-id", sp, kernel.StatusProved, kernel.RuleRefl, "y == y", kernel.ReflEvidence{Expr: "y"})
	if err := kernel.Verify(kernel.FinalizeCert("", []kernel.Obligation{dup1, dup2})); err == nil {
		t.Errorf("REGRESSION: duplicate Obligation.ID accepted")
	} else {
		t.Logf("BLOCKED duplicate_obligation_id: %v", err)
	}
	if err := kernel.Verify(kernel.FinalizeCert("not-a-sha", []kernel.Obligation{dup1})); err == nil {
		t.Errorf("REGRESSION: invalid SourceSHA256 accepted")
	} else {
		t.Logf("BLOCKED invalid_source_sha256: %v", err)
	}
}
