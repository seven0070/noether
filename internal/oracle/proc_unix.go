//go:build unix

package oracle

import (
	"os/exec"
	"syscall"
	"time"
)

// configureProcessGroup isolates external solver/checker subprocesses in their
// own POSIX process group so context cancellation kills the entire process tree
// and WaitDelay prevents blocking indefinitely on inherited stdout/stderr pipes.
func configureProcessGroup(cmd *exec.Cmd) {
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	cmd.WaitDelay = 250 * time.Millisecond
	cmd.Cancel = func() error {
		if cmd.Process != nil {
			_ = syscall.Kill(-cmd.Process.Pid, syscall.SIGKILL)
		}
		return nil
	}
}
