package ledger

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/kernel"
)

// The optional Python Claude Code-style guard hook (tools/claude_hook, outside the Go core) appends its
// decisions to this same ledger. The Go reader must parse them with the unchanged Entry format, and the
// hook must never record a rank above UNKNOWN (allow) / REFUTED (deny).
func TestGuardHookEntriesParseWithUnchangedFormat(t *testing.T) {
	py, err := exec.LookPath("python3")
	if err != nil {
		t.Skip("python3 not available")
	}
	script := filepath.Join("..", "..", "tools", "claude_hook", "noether_guard.py")
	if _, err := os.Stat(script); err != nil {
		t.Skip("guard hook not present")
	}
	dir := t.TempDir()
	lp := filepath.Join(dir, "ledger.jsonl")
	run := func(cmd string) int {
		c := exec.Command(py, script)
		c.Env = append(os.Environ(), "NOETHER_LEDGER="+lp, "PYTHONDONTWRITEBYTECODE=1", "NOETHER_GUARD_WORKSPACES="+dir)
		c.Stdin = strings.NewReader(`{"tool_name":"Bash","cwd":"` + dir + `","tool_input":{"command":"` + cmd + `"}}`)
		if err := c.Run(); err != nil {
			if ee, ok := err.(*exec.ExitError); ok {
				return ee.ExitCode()
			}
			t.Fatal(err)
		}
		return 0
	}
	if rc := run("ls"); rc != 0 {
		t.Fatalf("allow exit=%d", rc)
	}
	if rc := run("echo x > /etc/noether-guard-test"); rc != 2 {
		t.Fatalf("deny exit=%d", rc)
	}
	es, err := ReadAll(lp)
	if err != nil || len(es) != 2 {
		t.Fatalf("ReadAll: %v entries=%d", err, len(es))
	}
	if es[0].Move != "guard" || es[0].Status != kernel.StatusUnknown || es[0].ExitCode != 0 || es[0].Engine != "claude_hook" {
		t.Fatalf("allow entry: %+v", es[0])
	}
	if es[1].Status != kernel.StatusRefuted || es[1].ExitCode != 2 || es[1].ErrorCode != "GUARD_DENY" || es[1].Hint == "" {
		t.Fatalf("deny entry: %+v", es[1])
	}
	for _, e := range es {
		if e.TimestampUTC == "" || len(e.SourceSHA256) != 64 || !strings.HasPrefix(e.Target, "guard:") {
			t.Fatalf("malformed entry: %+v", e)
		}
	}
	sum, err := Summarize(lp, 5)
	if err != nil || sum.TotalMoves != 2 || sum.VerifiedWins != 0 || sum.ByMove["guard"] != 2 {
		t.Fatalf("summary: %+v err=%v", sum, err)
	}
}
