package aibridge

import (
	"bytes"
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/diag"
	"noether/internal/kernel"
)

func TestVerifyRequestAllModesAndEngines(t *testing.T) {
	engines := []string{"vm", "tree"}
	for _, eng := range engines {
		t.Run("program_"+eng, func(t *testing.T) {
			req := Request{
				ID:     "prog-1",
				Mode:   "program",
				Source: `let x = 2 + 3` + "\n" + `println("sum=", x)` + "\n" + `theorem add_comm(a: Rat, b: Rat) { a + b == b + a } by poly` + "\n",
				Strict: true,
			}
			resp := VerifyRequest(req, VerifyOptions{Engine: eng})
			if resp.Status != "PROVED" {
				t.Fatalf("expected PROVED, got %s (diags=%+v)", resp.Status, resp.Diagnostics)
			}
			if !resp.CertValid || !resp.TCBVerified {
				t.Fatalf("expected cert_valid & tcb_verified true, got cert_valid=%v tcb_verified=%v", resp.CertValid, resp.TCBVerified)
			}
			if len(resp.CertDigest) != 64 {
				t.Fatalf("expected 64-hex cert digest, got %q", resp.CertDigest)
			}
			if !strings.Contains(resp.StdoutExcerpt, "sum= 5") {
				t.Fatalf("unexpected stdout excerpt: %q", resp.StdoutExcerpt)
			}
			if resp.Metrics.Engine != eng {
				t.Fatalf("expected engine %s, got %s", eng, resp.Metrics.Engine)
			}
		})

		t.Run("conjecture_proved_"+eng, func(t *testing.T) {
			req := Request{
				ID:     "conj-1",
				Mode:   "conjecture",
				Source: `theorem sq_diff(a: Rat, b: Rat) { (a + b) * (a - b) == a^2 - b^2 } by poly` + "\n",
				Strict: true,
			}
			resp := VerifyRequest(req, VerifyOptions{Engine: eng})
			if resp.Status != "PROVED" || !resp.TCBVerified || !resp.CertValid {
				t.Fatalf("expected PROVED+tcb_verified, got %+v", resp)
			}
		})

		t.Run("conjecture_refuted_"+eng, func(t *testing.T) {
			req := Request{
				ID:     "conj-bad",
				Mode:   "conjecture",
				Source: `theorem bad(x: Int) { x >= 0 } by auto` + "\n",
				Strict: true,
			}
			resp := VerifyRequest(req, VerifyOptions{Engine: eng})
			if resp.Status != "REFUTED" {
				t.Fatalf("expected REFUTED, got %s (diags=%+v)", resp.Status, resp.Diagnostics)
			}
			if len(resp.Counterexample) == 0 {
				t.Fatalf("expected counterexample on refuted conjecture, got %+v", resp)
			}
			if len(resp.RepairHints) == 0 {
				t.Fatalf("expected repair hints on refuted conjecture")
			}
		})
	}

	t.Run("witness_cert_only_valid_and_tampered", func(t *testing.T) {
		ev, _ := json.Marshal(kernel.ReflEvidence{Expr: "1"})
		cert := kernel.FinalizeCert(strings.Repeat("a", 64), []kernel.Obligation{
			{
				ID:       "o1",
				Status:   kernel.StatusProved,
				Rule:     kernel.RuleRefl,
				Goal:     "1 == 1",
				Evidence: ev,
			},
		})
		raw, err := kernel.MarshalCert(cert)
		if err != nil {
			t.Fatalf("marshal cert: %v", err)
		}

		resp := VerifyRequest(Request{
			ID:       "wit-ok",
			Mode:     "witness",
			CertJSON: string(raw),
		}, VerifyOptions{})
		if resp.Status != "PROVED" || !resp.CertValid || !resp.TCBVerified || resp.CertDigest != cert.KernelDigestSHA256 {
			t.Fatalf("expected valid witness cert, got %+v", resp)
		}

		// Tamper with digest.
		tampered := strings.Replace(string(raw), cert.KernelDigestSHA256, strings.Repeat("0", 64), 1)
		badResp := VerifyRequest(Request{
			ID:       "wit-bad",
			Mode:     "witness",
			CertJSON: tampered,
		}, VerifyOptions{})
		if badResp.Status != StatusInvalid || badResp.CertValid || badResp.TCBVerified {
			t.Fatalf("expected tampered cert INVALID, got %+v", badResp)
		}
		if len(badResp.RepairHints) == 0 {
			t.Fatalf("expected repair hints for tampered cert")
		}
	})

	t.Run("invalid_mode", func(t *testing.T) {
		resp := VerifyRequest(Request{ID: "m-bad", Mode: "bogus", Source: "let x = 1"}, VerifyOptions{})
		if resp.Status != StatusInvalid {
			t.Fatalf("expected INVALID, got %s", resp.Status)
		}
	})
}

func TestDecodeStrictRequestRejections(t *testing.T) {
	// Valid request passes.
	if req, err := DecodeStrictRequest([]byte(`{"id":"1","mode":"program","source":"let x = 1"}`)); err != nil || req.ID != "1" {
		t.Fatalf("expected valid request, got req=%+v err=%v", req, err)
	}

	cases := []struct {
		name string
		data []byte
	}{
		{"empty", []byte("")},
		{"non_object", []byte(`[1,2,3]`)},
		{"dup_key", []byte(`{"id":"1","id":"2","mode":"program","source":"let x = 1"}`)},
		{"case_variant_dup_key", []byte(`{"id":"1","ID":"2","mode":"program","source":"let x = 1"}`)},
		{"unknown_field", []byte(`{"id":"1","mode":"program","source":"let x = 1","extra":true}`)},
		{"wrong_case_field", []byte(`{"Id":"1","mode":"program","source":"let x = 1"}`)},
		{"trailing_token", []byte(`{"id":"1","mode":"program","source":"let x = 1"} {}`)},
		{"trailing_garbage", []byte(`{"id":"1","mode":"program","source":"let x = 1"} garbage`)},
		{"oversize_frame", []byte(`{"id":"1","mode":"program","source":"` + strings.Repeat("a", MaxRequestBytes) + `"}`)},
		{"depth_exceeded", []byte(`{"id":"1","limits":` + strings.Repeat("[", 130) + strings.Repeat("]", 130) + `}`)},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := DecodeStrictRequest(tc.data); err == nil {
				t.Fatalf("expected rejection for %s, got nil error", tc.name)
			}
		})
	}
}

func TestServeNDJSON(t *testing.T) {
	input := strings.Join([]string{
		"",
		`{"id":"bad-dup","id":"dup","mode":"program","source":"let x = 1"}`,
		`{"id":"ok-1","mode":"conjecture","source":"theorem t(x: Rat) { x + 0 == x } by poly"}`,
		`{"id":"oversize","source":"` + strings.Repeat("x", MaxRequestBytes) + `"}`,
		`{"id":"ok-2","mode":"program","source":"println(42)"}`,
	}, "\n") + "\n"

	var out bytes.Buffer
	if err := ServeNDJSON(strings.NewReader(input), &out, VerifyOptions{Engine: "vm"}); err != nil {
		t.Fatalf("ServeNDJSON error: %v", err)
	}
	lines := strings.Split(strings.TrimSpace(out.String()), "\n")
	if len(lines) != 4 {
		t.Fatalf("expected 4 NDJSON response lines, got %d:\n%s", len(lines), out.String())
	}

	var r0, r1, r2, r3 Response
	for i, dst := range []*Response{&r0, &r1, &r2, &r3} {
		if err := json.Unmarshal([]byte(lines[i]), dst); err != nil {
			t.Fatalf("line %d invalid JSON: %v", i, err)
		}
	}
	if r0.Status != StatusInvalid || r0.Diagnostics[0].Code != "E_INVALID_REQUEST" {
		t.Fatalf("expected dup-key INVALID, got %+v", r0)
	}
	if r1.ID != "ok-1" || r1.Status != "PROVED" || !r1.TCBVerified {
		t.Fatalf("expected ok-1 PROVED, got %+v", r1)
	}
	if r2.Status != StatusInvalid {
		t.Fatalf("expected oversize INVALID, got %+v", r2)
	}
	if r3.ID != "ok-2" || !strings.Contains(r3.StdoutExcerpt, "42") {
		t.Fatalf("expected ok-2 stdout 42, got %+v", r3)
	}
}

func TestServeRPC(t *testing.T) {
	input := strings.Join([]string{
		`{"jsonrpc":"2.0","id":1,"method":"ping"}`,
		`{"jsonrpc":"2.0","id":2,"method":"capabilities"}`,
		`{"jsonrpc":"2.0","id":3,"method":"verify","params":{"id":"r3","mode":"conjecture","source":"theorem t(x: Rat) { x * 1 == x } by poly"}}`,
		`{"jsonrpc":"2.0","id":4,"method":"unknown_method"}`,
		`{"jsonrpc":"2.0","id":5,"method":"verify","params":{"id":"a","id":"b"}}`,
		`{"jsonrpc":"2.0","id":6,"method":"verify","params":"bad-params"}`,
		`{"jsonrpc":"1.0","id":7,"method":"ping"}`,
		`not json`,
	}, "\n") + "\n"

	var out bytes.Buffer
	if err := ServeRPC(strings.NewReader(input), &out, VerifyOptions{Engine: "vm"}); err != nil {
		t.Fatalf("ServeRPC error: %v", err)
	}
	lines := strings.Split(strings.TrimSpace(out.String()), "\n")
	if len(lines) != 8 {
		t.Fatalf("expected 8 RPC lines, got %d:\n%s", len(lines), out.String())
	}

	var resps []rpcResponse
	for i, line := range lines {
		var rr rpcResponse
		if err := json.Unmarshal([]byte(line), &rr); err != nil {
			t.Fatalf("line %d invalid JSON: %v", i, err)
		}
		resps = append(resps, rr)
	}
	if resps[0].Error != nil || resps[1].Error != nil {
		t.Fatalf("expected ping/capabilities ok, got %+v %+v", resps[0], resps[1])
	}
	if resps[2].Error != nil {
		t.Fatalf("expected verify ok, got %+v", resps[2])
	}
	var vr Response
	rawRes, _ := json.Marshal(resps[2].Result)
	if err := json.Unmarshal(rawRes, &vr); err != nil || vr.Status != "PROVED" || !vr.TCBVerified {
		t.Fatalf("expected verify PROVED, got %+v (err=%v)", vr, err)
	}
	if resps[3].Error == nil || resps[3].Error.Code != -32601 {
		t.Fatalf("expected -32601, got %+v", resps[3].Error)
	}
	if resps[4].Error == nil || resps[4].Error.Code != -32700 {
		t.Fatalf("expected -32700 for dup key, got %+v", resps[4].Error)
	}
	if resps[5].Error == nil || resps[5].Error.Code != -32602 {
		t.Fatalf("expected -32602 for non-object params, got %+v", resps[5].Error)
	}
	if resps[6].Error == nil || resps[6].Error.Code != -32600 {
		t.Fatalf("expected -32600, got %+v", resps[6].Error)
	}
	if resps[7].Error == nil || resps[7].Error.Code != -32700 {
		t.Fatalf("expected -32700, got %+v", resps[7].Error)
	}
}

func TestRepairHintsMapping(t *testing.T) {
	codes := []string{
		"E_DIM_MISMATCH",
		"E_VC_REFUTED",
		"E_VC_UNPROVED",
		"E_PROMO_UNCERTIFIED",
		"E_SANDBOX_DENIED",
		"E_STEP_LIMIT",
		"E_OOM",
		"E_TIMEOUT",
		"E_CERT_TAMPERED",
		"E_CERT_INVALID",
		"E_PARSE_SYNTAX",
		"E_TYPE_MISMATCH",
	}
	for _, code := range codes {
		hints := RepairHints([]diag.Diagnostic{{Code: code, Severity: "error"}}, StatusInvalid)
		if len(hints) == 0 {
			t.Fatalf("expected non-empty repair hint for %s", code)
		}
	}
}

func TestSandboxEscapesBlocked(t *testing.T) {
	targetFile := filepath.Join(t.TempDir(), "should-never-exist.svg")
	_ = os.Remove(targetFile)

	for _, eng := range []string{"vm", "tree"} {
		t.Run("plot_svg_"+eng, func(t *testing.T) {
			resp := VerifyRequest(Request{
				ID:     "esc-svg",
				Mode:   "program",
				Source: `plot_svg("` + filepath.ToSlash(targetFile) + `", "<svg/>")` + "\n",
			}, VerifyOptions{Engine: eng})
			if resp.Status != StatusInvalid {
				t.Fatalf("expected INVALID for plot_svg, got %+v", resp)
			}
			if !hasDiagCode(resp.Diagnostics, "E_SANDBOX_DENIED") {
				t.Fatalf("expected E_SANDBOX_DENIED, got %+v", resp.Diagnostics)
			}
			if _, err := os.Stat(targetFile); !os.IsNotExist(err) {
				t.Fatalf("sandbox escape created file %s", targetFile)
			}
		})

		t.Run("fs_import_"+eng, func(t *testing.T) {
			resp := VerifyRequest(Request{
				ID:     "esc-imp",
				Mode:   "program",
				Source: `import "/etc/passwd"` + "\n",
			}, VerifyOptions{Engine: eng})
			if resp.Status != StatusInvalid || !hasDiagCode(resp.Diagnostics, "E_SANDBOX_DENIED") {
				t.Fatalf("expected E_SANDBOX_DENIED for import, got %+v", resp)
			}
		})

		t.Run("max_steps_"+eng, func(t *testing.T) {
			resp := VerifyRequest(Request{
				ID:     "esc-steps",
				Mode:   "program",
				Source: `let mut i = 0` + "\n" + `while true { i = i + 1 }` + "\n",
				Limits: Limits{MaxSteps: 500, TimeoutMS: 2000},
			}, VerifyOptions{Engine: eng})
			if resp.Status != StatusInvalid || !hasDiagCode(resp.Diagnostics, "E_STEP_LIMIT") {
				t.Fatalf("expected E_STEP_LIMIT, got %+v", resp)
			}
		})

		t.Run("timeout_"+eng, func(t *testing.T) {
			resp := VerifyRequest(Request{
				ID:     "esc-timeout",
				Mode:   "program",
				Source: `let mut i = 0` + "\n" + `while true { i = i + 1 }` + "\n",
				Limits: Limits{MaxSteps: 100_000_000, TimeoutMS: 50},
			}, VerifyOptions{Engine: eng})
			if resp.Status != StatusInvalid || (!hasDiagCode(resp.Diagnostics, "E_TIMEOUT") && !hasDiagCode(resp.Diagnostics, "E_STEP_LIMIT")) {
				t.Fatalf("expected E_TIMEOUT (or E_STEP_LIMIT), got %+v", resp)
			}
		})

		t.Run("oom_zeros_"+eng, func(t *testing.T) {
			resp := VerifyRequest(Request{
				ID:     "esc-oom",
				Mode:   "program",
				Source: `let m = zeros([10000, 10000])` + "\n",
				Limits: Limits{MaxMemMB: 64, TimeoutMS: 2000},
			}, VerifyOptions{Engine: eng})
			if resp.Status != StatusInvalid || !hasDiagCode(resp.Diagnostics, "E_OOM") {
				t.Fatalf("expected E_OOM for huge zeros tensor, got %+v", resp)
			}
		})
	}
}

func TestOfflineProposerFullLoop(t *testing.T) {
	p := NewOfflineProposer()
	steps, err := RunConjectureLoop(p, VerifyOptions{Engine: "vm"})
	if err != nil {
		t.Fatalf("RunConjectureLoop error: %v", err)
	}
	if len(steps) != 6 {
		t.Fatalf("expected 6 loop steps, got %d", len(steps))
	}

	// ep1a: false conjecture -> REFUTED w/ counterexample.
	if steps[0].Response.Status != "REFUTED" || len(steps[0].Response.Counterexample) == 0 {
		t.Fatalf("step 0 expected REFUTED w/ counterexample, got %+v", steps[0].Response)
	}
	// ep1b: repaired -> PROVED w/ tcb_verified.
	if steps[1].Response.Status != "PROVED" || !steps[1].Response.TCBVerified {
		t.Fatalf("step 1 expected PROVED+tcb_verified, got %+v", steps[1].Response)
	}
	// ep2a: dim mismatch -> INVALID w/ E_DIM_MISMATCH.
	if steps[2].Response.Status != StatusInvalid || !hasDiagCode(steps[2].Response.Diagnostics, "E_DIM_MISMATCH") {
		t.Fatalf("step 2 expected INVALID w/ E_DIM_MISMATCH, got %+v", steps[2].Response)
	}
	// ep2b: fixed SI unit + Buckingham Pi -> PROVED w/ tcb_verified.
	if steps[3].Response.Status != "PROVED" || !steps[3].Response.TCBVerified {
		t.Fatalf("step 3 expected PROVED+tcb_verified, got %+v", steps[3].Response)
	}
	// ep3: Q-SOS -> PROVED w/ tcb_verified.
	if steps[4].Response.Status != "PROVED" || !steps[4].Response.TCBVerified {
		t.Fatalf("step 4 expected PROVED+tcb_verified, got %+v", steps[4].Response)
	}
	// ep4: Ramsey R(3,3) K_6 -> REFUTED w/ RUP cert & tcb_verified.
	if steps[5].Response.Status != "REFUTED" || !steps[5].Response.TCBVerified || !steps[5].Response.CertValid {
		t.Fatalf("step 5 expected REFUTED+tcb_verified, got %+v", steps[5].Response)
	}
}

func TestHTTPProposerEnvAndMockServer(t *testing.T) {
	t.Setenv("NOETHER_AI_ENDPOINT", "")
	t.Setenv("NOETHER_AI_API_KEY", "")
	t.Setenv("NOETHER_AI_MODEL", "")
	if _, err := NewHTTPProposerFromEnv(); err == nil {
		t.Fatalf("expected error when env vars are unset")
	}

	call := 0
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.Header.Get("Authorization") != "Bearer test-key" {
			http.Error(w, "unauthorized", http.StatusUnauthorized)
			return
		}
		call++
		var content string
		if call == 1 {
			content = `{"mode":"conjecture","source":"theorem bad(x: Int) { x >= 0 } by auto","strict":true}`
		} else {
			content = `{"mode":"conjecture","source":"theorem good(x: Rat) { (x + 1)^2 == x^2 + 2*x + 1 } by poly","strict":true}`
		}
		_ = json.NewEncoder(w).Encode(map[string]any{
			"choices": []map[string]any{
				{"message": map[string]string{"role": "assistant", "content": content}},
			},
		})
	}))
	defer srv.Close()

	p, err := NewHTTPProposer(HTTPProposerConfig{
		Endpoint: srv.URL,
		APIKey:   "test-key",
		Model:    "mock-model",
		MaxSteps: 2,
	})
	if err != nil {
		t.Fatalf("NewHTTPProposer error: %v", err)
	}
	steps, err := RunConjectureLoop(p, VerifyOptions{Engine: "vm"})
	if err != nil {
		t.Fatalf("RunConjectureLoop error: %v", err)
	}
	if len(steps) != 2 {
		t.Fatalf("expected 2 steps, got %d", len(steps))
	}
	if steps[0].Response.Status != "REFUTED" {
		t.Fatalf("expected step 0 REFUTED, got %+v", steps[0].Response)
	}
	if steps[1].Response.Status != "PROVED" || !steps[1].Response.TCBVerified {
		t.Fatalf("expected step 1 PROVED+tcb_verified, got %+v", steps[1].Response)
	}
}

func TestRunWorkerMainAndStdoutCap(t *testing.T) {
	var out bytes.Buffer
	rc := RunWorkerMain(strings.NewReader(`{"id":"w1","mode":"conjecture","source":"theorem t(a: Rat) { a - a == 0 } by poly"}`), &out, VerifyOptions{Engine: "vm"})
	if rc != 0 {
		t.Fatalf("expected exit 0, got %d (out=%s)", rc, out.String())
	}
	var resp Response
	if err := json.Unmarshal(out.Bytes(), &resp); err != nil {
		t.Fatalf("invalid worker JSON: %v", err)
	}
	if resp.ID != "w1" || resp.Status != "PROVED" || !resp.TCBVerified {
		t.Fatalf("unexpected worker response: %+v", resp)
	}

	// Malformed frame returns non-zero with INVALID JSON.
	out.Reset()
	rc = RunWorkerMain(strings.NewReader(`{"id":"a","id":"b"}`), &out, VerifyOptions{Engine: "vm"})
	if rc == 0 {
		t.Fatalf("expected non-zero exit for duplicate key")
	}
	var badResp Response
	if err := json.Unmarshal(out.Bytes(), &badResp); err != nil || badResp.Status != StatusInvalid {
		t.Fatalf("expected INVALID JSON on bad worker input, got %s (err=%v)", out.String(), err)
	}

	// Stdout excerpt capping.
	b := &boundedBuffer{limit: 64}
	b.WriteString(strings.Repeat("A", 200))
	if int64(len(b.String())) > 64 {
		t.Fatalf("boundedBuffer exceeded cap: %d", len(b.String()))
	}
}

func hasDiagCode(diags []diag.Diagnostic, code string) bool {
	for _, d := range diags {
		if d.Code == code {
			return true
		}
	}
	return false
}
