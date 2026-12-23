# noether_guard (optional external adapter)

Python 3 stdlib-only PreToolUse hook for Claude Code-style hosts. Not part of the Go core or the TCB.
Denies (exit 2): `noether repair` run unsandboxed/weaker, writes outside the allowed workspace, and
(with `--require-verify`) use of a certificate path that `bin/noether-verify` does not accept.

    {"hooks": {"PreToolUse": [{"matcher": "Bash|Write|Edit|MultiEdit",
       "hooks": [{"type": "command", "command": "python3 tools/claude_hook/noether_guard.py --require-verify"}]}]}}

Config: `--workspace DIR` / `NOETHER_GUARD_WORKSPACES`, `--verify-bin` / `NOETHER_VERIFY_BIN`, `--json`.
Tests: `python3 -m unittest discover -s tools/claude_hook`. Claude Code is not installed or required.
Ledger: each decision is appended to the Level 1 move ledger (`.noether-ledger.jsonl` in the tool call's cwd, or `NOETHER_LEDGER`;
`off` disables), in the unchanged `internal/ledger.Entry` JSON format: `move="guard"`, `engine="claude_hook"`,
`target="guard:<tool>[:<path>]"`, deny = `REFUTED` + `error_code=GUARD_DENY`, allow = `UNKNOWN` (static analysis is not a proof).
Raw commands are never copied (only a SHA-256). Recording is best-effort and cannot change a decision.
Known limits: static shell analysis only (no dynamic expansion); unresolvable write targets are denied.
