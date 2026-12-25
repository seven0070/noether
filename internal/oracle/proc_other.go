//go:build !unix

package oracle

import (
	"os/exec"
	"time"
)

// configureProcessGroup sets WaitDelay on non-Unix targets (including wasm/windows)
// without importing POSIX-only syscall.Kill APIs.
func configureProcessGroup(cmd *exec.Cmd) {
	cmd.WaitDelay = 250 * time.Millisecond
}
