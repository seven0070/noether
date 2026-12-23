package repair

import (
	"fmt"

	"noether/internal/sandbox"
)

// SealError reports that repair cannot run sealed: the bwrap minimal-rootfs sandbox
// (linux-bwrap-fs-net-pid[+prlimit]) is unavailable on this host. Repair FAILS CLOSED: it never
// falls back to executing a candidate program on the host (no tempdir fallback, no unshare-only
// mode that still sees the host filesystem).
type SealError struct {
	Mode   sandbox.IsolationMode
	Detail string // set when the failure is not about the sandbox mode (e.g. no noether binary)
}

func (e *SealError) Error() string {
	if e.Detail != "" {
		return "repair cannot run sealed: " + e.Detail
	}
	m := string(e.Mode)
	if m == "" {
		m = "none"
	}
	return fmt.Sprintf("repair cannot run sealed: the bwrap filesystem sandbox (%s) is unavailable (detected mode %q); refusing to execute candidate programs on the host", sandbox.ModeBwrapFSNetPidPrlimit, m)
}

// SealStatus reports (from a probe that really ran a process in each candidate sandbox) whether
// the sealed sandbox is available. It returns the detected isolation mode and a *SealError when
// repair could not run sealed.
func SealStatus() (sandbox.IsolationMode, error) {
	m := sandbox.DetectIsolationMode()
	if !m.IsBwrapFS() {
		return m, &SealError{Mode: m}
	}
	return m, nil
}
