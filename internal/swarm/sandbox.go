package swarm

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"sync"
	"syscall"
	"time"
)

// IsolationMode names the strongest sandbox primitive available on this host.
type IsolationMode string

const (
	// ModeUserNetPidPrlimit: user + net + pid namespaces (unshare) with prlimit resource caps.
	ModeUserNetPidPrlimit IsolationMode = "linux-userns-netns-pidns+prlimit"
	// ModeUserNetPid: namespaces without prlimit (prlimit binary missing).
	ModeUserNetPid IsolationMode = "linux-userns-netns-pidns"
	// ModeBwrapPrlimit: bubblewrap (--unshare-all, read-only root) with prlimit.
	ModeBwrapPrlimit IsolationMode = "bwrap+prlimit"
	// ModeBwrap: bubblewrap without prlimit.
	ModeBwrap IsolationMode = "bwrap"
	// ModeTempdirFallback: no namespace isolation; only a private temp workdir (+ prlimit if present).
	ModeTempdirFallback IsolationMode = "tempdir-fallback"
)

// Isolated reports whether the mode provides network namespace isolation.
func (m IsolationMode) Isolated() bool { return m != ModeTempdirFallback && m != "" }

const (
	unshareBin = "/usr/bin/unshare"
	prlimitBin = "/usr/bin/prlimit"
	bwrapBin   = "/usr/bin/bwrap"
)

var (
	detectOnce sync.Once
	detected   IsolationMode
)

// DetectIsolationMode probes (once, by really executing a trivial command in each
// candidate sandbox) which isolation the host supports. It never assumes: a mode is
// only reported if a probe command actually ran inside it.
func DetectIsolationMode() IsolationMode {
	detectOnce.Do(func() { detected = probeMode() })
	return detected
}

func fileExec(p string) bool {
	st, err := os.Stat(p)
	return err == nil && !st.IsDir() && st.Mode()&0o111 != 0
}

func probe(argv []string) bool {
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
	defer cancel()
	return exec.CommandContext(ctx, argv[0], argv[1:]...).Run() == nil
}

func probeMode() IsolationMode {
	havePrlimit := fileExec(prlimitBin) && probe([]string{prlimitBin, "--as=4294967296", "--", "/bin/true"})
	if fileExec(unshareBin) && probe(unshareArgv("/bin/true")) {
		if havePrlimit {
			return ModeUserNetPidPrlimit
		}
		return ModeUserNetPid
	}
	if fileExec(bwrapBin) && probe(bwrapArgv(os.TempDir(), "/bin/true")) {
		if havePrlimit {
			return ModeBwrapPrlimit
		}
		return ModeBwrap
	}
	return ModeTempdirFallback
}

func unshareArgv(cmd ...string) []string {
	return append([]string{unshareBin, "--user", "--map-root-user", "--net", "--pid", "--fork", "--kill-child", "--"}, cmd...)
}

func bwrapArgv(workdir string, cmd ...string) []string {
	a := []string{bwrapBin, "--unshare-all", "--die-with-parent", "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc",
		"--tmpfs", "/tmp", "--bind", workdir, workdir, "--chdir", workdir, "--"}
	return append(a, cmd...)
}

// SandboxSpec describes one sandboxed command.
type SandboxSpec struct {
	// Argv is the command to run (Argv[0] must be an absolute path or resolvable on PATH).
	Argv []string
	// Inputs are host files copied (never linked) into the private workdir.
	Inputs []string
	// ForceMode overrides auto-detection (e.g. to test the fallback path). Empty = auto.
	ForceMode IsolationMode
	// MemBytes is the address-space cap (prlimit --as). 0 = 4 GiB. Negative = none.
	MemBytes int64
	// CPUSeconds is the CPU-time cap (prlimit --cpu). 0 = 120. Negative = none.
	CPUSeconds int64
	// Timeout is the wall-clock cap. 0 = 120s.
	Timeout time.Duration
	// KeepDir leaves the workdir in place (caller must remove it). Default: always cleaned.
	KeepDir bool
	// Env is the full environment. Nil = minimal (PATH, HOME=workdir, TMPDIR=workdir).
	Env []string
}

// SandboxResult is the outcome of RunInSandbox.
type SandboxResult struct {
	IsolationMode  IsolationMode `json:"isolation_mode"`
	ExitCode       int           `json:"exit_code"`
	Stdout         string        `json:"stdout"`
	Stderr         string        `json:"stderr"`
	DurationMS     float64       `json:"duration_ms"`
	TimedOut       bool          `json:"timed_out"`
	SandboxDir     string        `json:"sandbox_dir"`
	SandboxCleaned bool          `json:"sandbox_cleaned"`       // true iff the dir was removed and verified gone
	InputPaths     []string      `json:"input_paths,omitempty"` // sandbox-side paths of copied Inputs
	Error          string        `json:"error,omitempty"`
}

type limitedBuf struct {
	buf bytes.Buffer
	max int
}

func (l *limitedBuf) Write(p []byte) (int, error) {
	if room := l.max - l.buf.Len(); room > 0 {
		if len(p) > room {
			l.buf.Write(p[:room])
		} else {
			l.buf.Write(p)
		}
	}
	return len(p), nil
}

// RunInSandbox runs spec.Argv inside a fresh disposable workdir under the strongest
// available isolation, then removes the workdir and verifies it is gone.
//
// Primary mode: unshare --user --map-root-user --net --pid --fork, wrapped by
// prlimit --as/--cpu. Inside, the process has no network (only a down loopback),
// is PID 1 of its own pid namespace, and runs with the caps above.
func RunInSandbox(spec SandboxSpec) SandboxResult {
	t0 := time.Now()
	res := SandboxResult{ExitCode: -1}
	mode := spec.ForceMode
	if mode == "" {
		mode = DetectIsolationMode()
	}
	res.IsolationMode = mode
	if len(spec.Argv) == 0 {
		res.Error = "empty argv"
		return res
	}
	dir, err := os.MkdirTemp("", "noether-sbx-*")
	if err != nil {
		res.Error = err.Error()
		return res
	}
	res.SandboxDir = dir
	finish := func() SandboxResult {
		if !spec.KeepDir {
			_ = os.RemoveAll(dir)
			_, statErr := os.Stat(dir)
			res.SandboxCleaned = errors.Is(statErr, os.ErrNotExist)
		}
		res.DurationMS = float64(time.Since(t0).Microseconds()) / 1000.0
		return res
	}

	for _, in := range spec.Inputs {
		data, err := os.ReadFile(in)
		if err != nil {
			res.Error = "copy input: " + err.Error()
			return finish()
		}
		dst := filepath.Join(dir, filepath.Base(in))
		if err := os.WriteFile(dst, data, 0o600); err != nil {
			res.Error = "copy input: " + err.Error()
			return finish()
		}
		res.InputPaths = append(res.InputPaths, dst)
	}

	mem, cpu, timeout := spec.MemBytes, spec.CPUSeconds, spec.Timeout
	if mem == 0 {
		mem = 4 << 30
	}
	if cpu == 0 {
		cpu = 120
	}
	if timeout == 0 {
		timeout = 120 * time.Second
	}

	var argv []string
	switch mode {
	case ModeUserNetPidPrlimit, ModeUserNetPid:
		argv = unshareArgv(spec.Argv...)
	case ModeBwrapPrlimit, ModeBwrap:
		argv = bwrapArgv(dir, spec.Argv...)
	default:
		argv = append([]string(nil), spec.Argv...)
	}
	usePrlimit := (mode == ModeUserNetPidPrlimit || mode == ModeBwrapPrlimit || mode == ModeTempdirFallback) && fileExec(prlimitBin)
	if usePrlimit {
		pre := []string{prlimitBin}
		if mem > 0 {
			pre = append(pre, "--as="+strconv.FormatInt(mem, 10))
		}
		if cpu > 0 {
			pre = append(pre, "--cpu="+strconv.FormatInt(cpu, 10))
		}
		pre = append(pre, "--")
		argv = append(pre, argv...)
	}

	ctx, cancel := context.WithTimeout(context.Background(), timeout)
	defer cancel()
	cmd := exec.CommandContext(ctx, argv[0], argv[1:]...)
	cmd.Dir = dir
	env := spec.Env
	if env == nil {
		env = []string{"PATH=/usr/local/bin:/usr/bin:/bin", "HOME=" + dir, "TMPDIR=" + dir, "LC_ALL=C"}
	}
	cmd.Env = env
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	cmd.Cancel = func() error { return syscall.Kill(-cmd.Process.Pid, syscall.SIGKILL) }
	cmd.WaitDelay = 2 * time.Second
	so, se := &limitedBuf{max: 1 << 20}, &limitedBuf{max: 1 << 20}
	cmd.Stdout, cmd.Stderr = so, se
	runErr := cmd.Run()
	res.Stdout, res.Stderr = so.buf.String(), se.buf.String()
	if ctx.Err() == context.DeadlineExceeded {
		res.TimedOut = true
	}
	var ee *exec.ExitError
	switch {
	case runErr == nil:
		res.ExitCode = 0
	case errors.As(runErr, &ee):
		res.ExitCode = ee.ExitCode()
	default:
		res.Error = runErr.Error()
	}
	if res.TimedOut {
		res.Error = fmt.Sprintf("timeout after %s", timeout)
	}
	return finish()
}
