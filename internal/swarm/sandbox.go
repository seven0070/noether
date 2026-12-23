package swarm

import "noether/internal/sandbox"

// The sandbox implementation lives in internal/sandbox (so internal/repair can use the very same
// sealed runner without an import cycle). These aliases keep the swarm API unchanged:
// swarm.RunInSandbox, swarm.SandboxSpec, swarm.ModeBwrapFSNetPidPrlimit, ...

type IsolationMode = sandbox.IsolationMode

const (
	ModeUserNetPidPrlimit    = sandbox.ModeUserNetPidPrlimit
	ModeUserNetPid           = sandbox.ModeUserNetPid
	ModeBwrapFSNetPidPrlimit = sandbox.ModeBwrapFSNetPidPrlimit
	ModeBwrapFSNetPid        = sandbox.ModeBwrapFSNetPid
	ModeBwrapPrlimit         = sandbox.ModeBwrapPrlimit
	ModeBwrap                = sandbox.ModeBwrap
	ModeTempdirFallback      = sandbox.ModeTempdirFallback
)

type (
	SandboxSpec   = sandbox.SandboxSpec
	SandboxResult = sandbox.SandboxResult
)

// DetectIsolationMode reports the strongest sandbox primitive that really runs on this host.
func DetectIsolationMode() IsolationMode { return sandbox.DetectIsolationMode() }

// RunInSandbox runs spec.Argv inside a fresh disposable sandbox (see internal/sandbox).
func RunInSandbox(spec SandboxSpec) SandboxResult { return sandbox.RunInSandbox(spec) }

func fileExec(p string) bool { return sandbox.FileExec(p) }
