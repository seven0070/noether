package oracle

import (
	"context"
	"os/exec"
	"runtime"
	"testing"
	"time"
)

func TestConfigureProcessGroupKillsGrandchild(t *testing.T) {
	if runtime.GOOS == "windows" || runtime.GOOS == "js" {
		t.Skip("POSIX process-group test requires unix")
	}
	ctx, cancel := context.WithTimeout(context.Background(), 150*time.Millisecond)
	defer cancel()

	// Spawn a shell that spawns a sleeping grandchild inheriting stdout/stderr.
	// Without Setpgid kill + WaitDelay, cmd.Run() would hang for ~10s waiting on the pipe.
	cmd := exec.CommandContext(ctx, "sh", "-c", "sleep 10 & wait")
	configureProcessGroup(cmd)

	start := time.Now()
	_ = cmd.Run()
	elapsed := time.Since(start)

	if elapsed > 2*time.Second {
		t.Fatalf("expected process-group cancel to return promptly (<2s), took %s", elapsed)
	}
	t.Logf("process-group cancel returned in %s", elapsed)
}
