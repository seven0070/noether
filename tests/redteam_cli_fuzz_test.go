package tests

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

type rtResult struct {
	stdout   string
	stderr   string
	exitCode int
	timedOut bool
}

func runRT(bin, workDir string, timeout time.Duration, stdin []byte, args ...string) rtResult {
	ctx, cancel := context.WithTimeout(context.Background(), timeout)
	defer cancel()

	cmd := exec.CommandContext(ctx, bin, args...)
	cmd.Dir = workDir
	if stdin != nil {
		cmd.Stdin = bytes.NewReader(stdin)
	}
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	err := cmd.Run()

	res := rtResult{
		stdout: stdout.String(),
		stderr: stderr.String(),
	}
	if err == nil {
		return res
	}
	if errors.Is(ctx.Err(), context.DeadlineExceeded) {
		res.timedOut = true
		res.exitCode = -1
		return res
	}
	var exitErr *exec.ExitError
	if errors.As(err, &exitErr) {
		res.exitCode = exitErr.ExitCode()
		return res
	}
	res.exitCode = -2
	res.stderr += "\nexec error: " + err.Error()
	return res
}

func rtIsCrash(r rtResult) bool {
	if r.exitCode < 0 && !r.timedOut {
		return true
	}
	if r.exitCode >= 128 {
		return true
	}
	for _, needle := range []string{"panic:", "fatal error:", "runtime error:", "SIGSEGV", "stack overflow"} {
		if strings.Contains(r.stderr, needle) {
			return true
		}
	}
	return false
}

func rtWriteFile(t *testing.T, dir, name string, data []byte) string {
	t.Helper()
	p := filepath.Join(dir, name)
	if err := os.WriteFile(p, data, 0o600); err != nil {
		t.Fatalf("write %s: %v", p, err)
	}
	return p
}

func TestRedTeamCLI(t *testing.T) {
	bin := buildNoetherBin(t)
	root := repoRoot(t)
	tmp := t.TempDir()
	ex := filepath.Join(root, "examples", "01_collatz_sieve.noe")

	t.Run("MalformedInputsAndArithmetic", func(t *testing.T) {
		cases := []struct {
			name    string
			cmd     string
			data    []byte
			timeout time.Duration
		}{
			{"empty", "check", []byte{}, 1500 * time.Millisecond},
			{"whitespace", "check", []byte("  \t\r\n  "), 1500 * time.Millisecond},
			{"nul_bytes", "check", []byte("\x00\x00let x = 1\x00"), 1500 * time.Millisecond},
			{"invalid_utf8", "check", []byte("\xff\xfe\x80\xc0\xaf let x = 1"), 1500 * time.Millisecond},
			{"utf8_bom", "check", []byte("\xef\xbb\xbflet x = 1\n"), 1500 * time.Millisecond},
			{"unicode_ident_emoji", "run", []byte("let α = 1\nlet s = \"🚀🎉\"\n"), 1500 * time.Millisecond},
			{"unclosed_str", "check", []byte("let s = \"hello"), 1500 * time.Millisecond},
			{"unclosed_raw_str", "check", []byte("let s = r\"hello"), 1500 * time.Millisecond},
			{"unclosed_block_comment", "check", []byte("/* hello /* nested */"), 1500 * time.Millisecond},
			{"bad_escape", "check", []byte("let s = \"\\q\\xZZ\\u{}\""), 1500 * time.Millisecond},
			{"huge_int_10k", "run", append(append([]byte("let x = "), bytes.Repeat([]byte("9"), 10000)...), '\n'), 1500 * time.Millisecond},
			{"huge_dec_1e999999", "run", []byte("let x = 1e999999\n"), 1500 * time.Millisecond},
			{"huge_dec_1e_neg99999999", "run", []byte("let x = 1e-99999999\n"), 400 * time.Millisecond},
			{"huge_pow_pos", "run", []byte("let x = 2^999999999\n"), 400 * time.Millisecond},
			{"huge_pow_neg", "run", []byte("let x = 2^(-999999999)\n"), 400 * time.Millisecond},
			{"huge_pow_rat", "run", []byte("let x = (3/2)^999999999\n"), 400 * time.Millisecond},
			{"div_zero", "run", []byte("let x = 1/0\n"), 1500 * time.Millisecond},
			{"mod_zero", "run", []byte("let x = 5%0\n"), 1500 * time.Millisecond},
			{"zero_pow_zero", "run", []byte("let x = 0^0\n"), 1500 * time.Millisecond},
			{"zero_pow_neg", "run", []byte("let x = 0^(-5)\n"), 1500 * time.Millisecond},
			{"neg_frac_pow", "run", []byte("let x = (-1)^(1/2)\n"), 1500 * time.Millisecond},
		}
		for _, tc := range cases {
			p := rtWriteFile(t, tmp, tc.name+".noe", tc.data)
			r := runRT(bin, tmp, tc.timeout, nil, tc.cmd, p)
			if r.timedOut {
				t.Errorf("%s (%s): timed out after %v (unbounded computation/OOM/hang)", tc.name, tc.cmd, tc.timeout)
			} else if rtIsCrash(r) {
				t.Errorf("%s (%s): crashed rc=%d stderr=%q", tc.name, tc.cmd, r.exitCode, rtTrunc(r.stderr, 240))
			}
		}
	})

	t.Run("DeepNesting", func(t *testing.T) {
		repeat := func(s string, n int) []byte { return bytes.Repeat([]byte(s), n) }
		cases := []struct {
			name    string
			args    []string
			data    []byte
			timeout time.Duration
		}{
			{"parens_500", []string{"check"}, append(append(append([]byte("let x = "), repeat("(", 500)...), '1'), repeat(")", 500)...), 1500 * time.Millisecond},
			{"parens_2000", []string{"check"}, append(append(append([]byte("let x = "), repeat("(", 2000)...), '1'), repeat(")", 2000)...), 1500 * time.Millisecond},
			{"parens_5000", []string{"check"}, append(append(append([]byte("let x = "), repeat("(", 5000)...), '1'), repeat(")", 5000)...), 1500 * time.Millisecond},
			{"braces_2000", []string{"check"}, append(append(append([]byte("let x = "), repeat("{", 2000)...), '1'), repeat("}", 2000)...), 1500 * time.Millisecond},
			{"brackets_2000", []string{"check"}, append(append(append([]byte("let x = "), repeat("[", 2000)...), '1'), repeat("]", 2000)...), 1500 * time.Millisecond},
			{"unary_minus_5000", []string{"check"}, append(append([]byte("let x = "), repeat("-", 5000)...), '1'), 1500 * time.Millisecond},
			{"unary_not_5000", []string{"check"}, append(append([]byte("let x = "), repeat("!", 5000)...), "true"...), 1500 * time.Millisecond},
			{"ifelse_500", []string{"check"}, append(append([]byte("let x = "), repeat("if true { 1 } else ", 500)...), "{ 2 }"...), 1500 * time.Millisecond},
			{"ifelse_2000", []string{"check"}, append(append([]byte("let x = "), repeat("if true { 1 } else ", 2000)...), "{ 2 }"...), 1500 * time.Millisecond},
			{"match_500", []string{"check"}, append(append(append([]byte("let x = "), repeat("match 1 { _ => ", 500)...), '1'), repeat(" }", 500)...), 1500 * time.Millisecond},
			{"match_2000", []string{"check"}, append(append(append([]byte("let x = "), repeat("match 1 { _ => ", 2000)...), '1'), repeat(" }", 2000)...), 1500 * time.Millisecond},
			{"block_comments_5000", []string{"check"}, append(append(repeat("/*", 5000), 'x'), repeat("*/", 5000)...), 1500 * time.Millisecond},
			{"unary_5000_ast_json", []string{"ast", "--json"}, append(append([]byte("let x = "), repeat("-", 5000)...), '1'), 500 * time.Millisecond},
		}
		for _, tc := range cases {
			p := rtWriteFile(t, tmp, tc.name+".noe", tc.data)
			args := append(append([]string{}, tc.args...), p)
			r := runRT(bin, tmp, tc.timeout, nil, args...)
			if r.timedOut {
				t.Errorf("%s: timed out after %v", tc.name, tc.timeout)
			} else if rtIsCrash(r) {
				t.Errorf("%s: crashed rc=%d stderr=%q", tc.name, r.exitCode, rtTrunc(r.stderr, 240))
			}
		}
	})

	t.Run("StrayRBraceHang", func(t *testing.T) {
		for _, tc := range []struct{ name, src string }{
			{"single_rbrace", "}"},
			{"fn_extra_rbrace", "fn f() { } }"},
			{"pub_rbrace", "pub }"},
			{"parens_rbrace", "(})"},
		} {
			p := rtWriteFile(t, tmp, tc.name+".noe", []byte(tc.src))
			r := runRT(bin, tmp, 300*time.Millisecond, nil, "check", p)
			if r.timedOut {
				t.Errorf("%s (%q): parser hung indefinitely", tc.name, tc.src)
			} else if rtIsCrash(r) {
				t.Errorf("%s (%q): crashed rc=%d", tc.name, tc.src, r.exitCode)
			}
		}
		if r := runRT(bin, tmp, 300*time.Millisecond, []byte("}\n:quit\n"), "repl"); r.timedOut {
			t.Errorf("repl on stray '}': hung indefinitely")
		}
	})

	t.Run("ResourceBoundsAndOverflows", func(t *testing.T) {
		cases := []struct {
			name    string
			args    []string
			src     string
			wantErr bool
			timeout time.Duration
		}{
			{"inf_while", []string{"run", "--max-steps", "1000"}, "let mut i = 0\nwhile true { i = i + 1 }\n", true, 1500 * time.Millisecond},
			{"nontail_rec", []string{"run", "--max-depth", "50"}, "fn f(n) { 1 + f(n + 1) }\nf(0)\n", true, 1500 * time.Millisecond},
			{"nontail_mutual", []string{"run", "--max-depth", "50"}, "fn a(n) { 1 + b(n + 1) }\nfn b(n) { 1 + a(n + 1) }\na(0)\n", true, 1500 * time.Millisecond},
			{"range_limit_op", []string{"run", "--engine=tree", "--max-steps", "5000"}, "let xs = 1..100000000\n", true, 1500 * time.Millisecond},
			{"range_limit_fn", []string{"run", "--max-steps", "5000"}, "let xs = range(0, 100000000)\n", true, 1500 * time.Millisecond},
			{"range_overflow_op", []string{"run", "--engine=tree"}, "let xs = (-9223372036854775808)..9223372036854775807\n", true, 1500 * time.Millisecond},
			{"range_overflow_fn", []string{"run"}, "let xs = range(-9223372036854775808, 9223372036854775807)\n", true, 1500 * time.Millisecond},
			{"range_fn_bigint_overflow", []string{"run"}, "let xs = range(0, 99999999999999999999999)\n", true, 1500 * time.Millisecond},
			{"str_doubling_oom", []string{"run", "--max-steps", "10000"}, "let mut s = \"abcd\"\nlet mut i = 0\nwhile i < 30 { s = s + s; i = i + 1 }\n", true, 400 * time.Millisecond},
		}
		for _, tc := range cases {
			p := rtWriteFile(t, tmp, tc.name+".noe", []byte(tc.src))
			args := append(append([]string{}, tc.args...), p)
			r := runRT(bin, tmp, tc.timeout, nil, args...)
			if r.timedOut {
				t.Errorf("%s: timed out after %v", tc.name, tc.timeout)
			} else if rtIsCrash(r) {
				t.Errorf("%s: crashed rc=%d stderr=%q", tc.name, r.exitCode, rtTrunc(r.stderr, 240))
			} else if tc.wantErr && r.exitCode == 0 {
				t.Errorf("%s: expected non-zero error exit, got rc=0 stdout=%q", tc.name, rtTrunc(r.stdout, 120))
			}
		}

		// Inclusive range at MaxInt64 wraps hi++ to MinInt64
		p := rtWriteFile(t, tmp, "range_incl_maxint64.noe", []byte("println(len(9223372036854775807..=9223372036854775807))\n"))
		r := runRT(bin, tmp, 1500*time.Millisecond, nil, "run", p)
		if r.exitCode != 0 || strings.TrimSpace(r.stdout) != "1" {
			t.Errorf("range_incl_maxint64: want rc=0 stdout=\"1\", got rc=%d stdout=%q stderr=%q", r.exitCode, r.stdout, rtTrunc(r.stderr, 160))
		}
	})

	t.Run("TruncatedAndRandomTokenSoup", func(t *testing.T) {
		raw, err := os.ReadFile(ex)
		if err != nil {
			t.Fatalf("read example: %v", err)
		}
		lines := strings.Split(string(raw), "\n")
		for i := 0; i <= len(lines); i += 4 {
			p := rtWriteFile(t, tmp, fmt.Sprintf("trunc_%d.noe", i), []byte(strings.Join(lines[:i], "\n")))
			r := runRT(bin, tmp, 1000*time.Millisecond, nil, "check", p)
			if r.timedOut || rtIsCrash(r) {
				t.Errorf("trunc_%d: timedOut=%v rc=%d stderr=%q", i, r.timedOut, r.exitCode, rtTrunc(r.stderr, 160))
			}
		}

		// Exclude "}" because StrayRBraceHang already flags the known RBRACE infinite loop.
		vocab := []string{
			"fn", "let", "mut", "const", "type", "dimension", "unit", "theorem", "prove", "by",
			"if", "else", "match", "for", "while", "in", "return", "break", "continue",
			"import", "from", "as", "pub", "test", "bench", "true", "false", "null", "_",
			"x", "y", "0", "1", "1.5", "0xFF", "\"hi\"", "r\"raw\"",
			"(", ")", "{", "[", "]", "<", ">", "==", "!=", "+", "-", "*", "/", "%", "^",
			"&&", "||", "!", "=", "=>", "->", ":", ";", ",", ".", "..", "..=", "|", "@", "#",
		}
		rng := rand.New(rand.NewSource(42))
		for i := 0; i < 60; i++ {
			n := 1 + rng.Intn(24)
			parts := make([]string, n)
			for j := range parts {
				parts[j] = vocab[rng.Intn(len(vocab))]
			}
			p := rtWriteFile(t, tmp, fmt.Sprintf("soup_%d.noe", i), []byte(strings.Join(parts, " ")))
			r := runRT(bin, tmp, 1000*time.Millisecond, nil, "check", p)
			if r.timedOut || rtIsCrash(r) {
				t.Errorf("soup_%d (%q): timedOut=%v rc=%d stderr=%q", i, strings.Join(parts, " "), r.timedOut, r.exitCode, rtTrunc(r.stderr, 160))
			}
		}
	})

	t.Run("CLIMatrixAndREPL", func(t *testing.T) {
		certPath := filepath.Join(tmp, "out.cert.json")
		emptyDir := filepath.Join(tmp, "emptydir")
		if err := os.Mkdir(emptyDir, 0o700); err != nil {
			t.Fatal(err)
		}

		// Help / unknown subcommand / unknown flags
		if r := runRT(bin, tmp, 1500*time.Millisecond, nil, "-h"); r.exitCode != 0 {
			t.Errorf("-h: want rc=0, got %d", r.exitCode)
		}
		if r := runRT(bin, tmp, 1500*time.Millisecond, nil, "--help"); r.exitCode != 0 {
			t.Errorf("--help: want rc=0, got %d", r.exitCode)
		}
		if r := runRT(bin, tmp, 1500*time.Millisecond, nil, "bogus-cmd"); r.exitCode != 2 {
			t.Errorf("unknown cmd: want rc=2, got %d", r.exitCode)
		}
		for _, sub := range []string{"run", "check", "prove", "verify-cert", "test", "repl", "ast", "bench"} {
			if r := runRT(bin, tmp, 1500*time.Millisecond, nil, sub, "--bogus-flag"); r.exitCode != 2 {
				t.Errorf("%s --bogus-flag: want rc=2, got %d", sub, r.exitCode)
			}
		}

		// Missing files & dir as file
		for _, sub := range []string{"run", "check", "prove", "verify-cert", "test", "ast", "bench"} {
			if r := runRT(bin, tmp, 1500*time.Millisecond, nil, sub, filepath.Join(tmp, "missing.noe")); r.exitCode == 0 {
				t.Errorf("%s missing file: expected non-zero exit, got rc=0 stdout=%q", sub, rtTrunc(r.stdout, 120))
			}
		}
		for _, sub := range []string{"run", "check", "prove", "verify-cert", "ast", "bench"} {
			if r := runRT(bin, tmp, 1500*time.Millisecond, nil, sub, emptyDir); r.exitCode == 0 {
				t.Errorf("%s dir as file: expected non-zero exit, got rc=0", sub)
			}
		}

		// Core subcommands + JSON output validity
		if r := runRT(bin, tmp, 2*time.Second, nil, "check", "--json", ex); r.exitCode != 0 || !json.Valid([]byte(r.stdout)) {
			t.Errorf("check --json: rc=%d validJSON=%v", r.exitCode, json.Valid([]byte(r.stdout)))
		}
		if r := runRT(bin, tmp, 2*time.Second, nil, "ast", "--json", ex); r.exitCode != 0 || !json.Valid([]byte(r.stdout)) {
			t.Errorf("ast --json: rc=%d validJSON=%v", r.exitCode, json.Valid([]byte(r.stdout)))
		}
		if r := runRT(bin, tmp, 2*time.Second, nil, "ast", "--raw", ex); r.exitCode != 0 || !strings.Contains(r.stdout, "&ast.File{") {
			t.Errorf("ast --raw: rc=%d stdout=%q", r.exitCode, rtTrunc(r.stdout, 120))
		}
		exProve := filepath.Join(root, "examples", "02_sos_and_quintic_root.noe")
		if r := runRT(bin, tmp, 2*time.Second, nil, "prove", "--cert", certPath, exProve); r.exitCode != 0 {
			t.Errorf("prove --cert: rc=%d stderr=%q", r.exitCode, rtTrunc(r.stderr, 160))
		}
		if r := runRT(bin, tmp, 2*time.Second, nil, "verify-cert", "--json", certPath); r.exitCode != 0 || !json.Valid([]byte(r.stdout)) {
			t.Errorf("verify-cert --json: rc=%d validJSON=%v", r.exitCode, json.Valid([]byte(r.stdout)))
		}
		for _, tc := range []struct {
			name string
			args []string
		}{
			{"run --json", []string{"run", "--json", ex}},
			{"prove --json", []string{"prove", "--json", exProve}},
			{"test --json", []string{"test", "--json", ex}},
			{"bench --json", []string{"bench", "--runs", "1", "--json", ex}},
		} {
			r := runRT(bin, tmp, 2*time.Second, nil, tc.args...)
			if r.exitCode != 0 || !json.Valid([]byte(r.stdout)) {
				t.Errorf("%s on example with println: rc=%d validJSON=%v stdout=%q", tc.name, r.exitCode, json.Valid([]byte(r.stdout)), rtTrunc(r.stdout, 120))
			}
		}

		// REPL full session + >64KB line
		replCert := filepath.Join(tmp, "repl.cert.json")
		replIn := strings.Join([]string{
			"let x = 40",
			"x + 2",
			":t x",
			":dim 5.0 [m/s]",
			":ast 1 + 2 * 3",
			":cert",
			":cert " + replCert,
			":help",
			":bogus",
			"let bad = @@@",
			"let y = (",
			"  x + 2",
			")",
			"y",
			":quit",
			"",
		}, "\n")
		r := runRT(bin, tmp, 2*time.Second, []byte(replIn), "repl")
		if r.timedOut || rtIsCrash(r) || r.exitCode != 0 {
			t.Errorf("repl session: timedOut=%v rc=%d stderr=%q", r.timedOut, r.exitCode, rtTrunc(r.stderr, 160))
		}
		for _, want := range []string{"42", "Int", "L^1 T^-1", "REPL commands:", "unknown command"} {
			if !strings.Contains(r.stdout, want) {
				t.Errorf("repl session missing %q", want)
			}
		}

		longLine := []byte("let s = \"" + strings.Repeat("a", 70000) + "\"\n:quit\n")
		if r := runRT(bin, tmp, 2*time.Second, longLine, "repl"); r.exitCode != 0 {
			t.Errorf("repl >64KB line: rc=%d stderr=%q", r.exitCode, rtTrunc(r.stderr, 160))
		}
	})
}

func rtTrunc(s string, n int) string {
	if len(s) <= n {
		return s
	}
	return s[:n] + "..."
}
