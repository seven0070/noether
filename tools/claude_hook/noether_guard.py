#!/usr/bin/env python3
"""noether_guard: a Claude Code-style PreToolUse hook that guards Noether's sandbox.

Python 3 standard library only. Not part of the Go core, not part of the TCB: it is an optional
external adapter. A host (Claude Code or anything that speaks the same hook protocol) pipes the
tool call as JSON on stdin; the guard answers with its exit code:

    0  allow
    2  deny   (the reason is printed on stderr, like the example PreToolUse hooks)

It denies shell commands that would

  1. run `noether repair` UNSANDBOXED or with a weaker sandbox: the tool call asks to disable the
     sandbox (dangerouslyDisableSandbox), a flag/env var switches the seal off, or a --policy file
     loosens the strict sandbox policy (allowUnsandboxedCommands, excludedCommands,
     enableWeakerNestedSandbox, network allow-lists, sandbox disabled);
  2. WRITE outside the allowed workspace(s): redirections, tee, cp/mv/rm/touch/mkdir/ln/install/
     truncate/chmod, sed -i, dd of=, curl -o, find -delete, `noether repair --apply` targets, and the
     Write/Edit/MultiEdit/NotebookEdit tools. A target that cannot be resolved statically
     (an unexpanded $VAR, a command substitution) is denied: fail closed;
  3. (optional, --require-verify) use a CERTIFICATE path without bin/noether-verify accepting it:
     the guard runs the independent verifier itself on every existing certificate path the command
     mentions and denies on any failure, and when the verifier binary is missing.

Configuration (flags or environment):
    --workspace DIR | NOETHER_GUARD_WORKSPACES   allowed write roots (repeatable / os.pathsep list);
                                                 default: the tool call's cwd, else $CLAUDE_PROJECT_DIR
    --require-verify | NOETHER_GUARD_REQUIRE_VERIFY=1
    --verify-bin PATH | NOETHER_VERIFY_BIN       default: <workspace>/bin/noether-verify, then ../../bin/
    --json                                       print a Claude Code hookSpecificOutput decision and exit 0
    NOETHER_LEDGER                               Level 1 move ledger path (same variable and semantics as the Go CLI:
                                                 unset = .noether-ledger.jsonl in the tool call's cwd; off/none/0/"" = no record)

Ledger: every decision is appended to the existing Level 1 move ledger (internal/ledger, JSONL, format unchanged)
as move "guard", target "guard:<tool>[:<path>]", engine "claude_hook", error_code GUARD_DENY / GUARD_ERROR on
refusals. Honest ranks: a deny is REFUTED (the action was refused); an allow is UNKNOWN, because a static allow is
not a safety proof. The guard never writes PROVED/CERTIFIED/BOUNDED/CHECKED. Recording is best-effort and never
changes the decision. Raw commands are not stored (only their SHA-256) so secrets on a command line are not copied.

Example .claude/settings.json:
  {"hooks": {"PreToolUse": [{"matcher": "Bash|Write|Edit|MultiEdit",
     "hooks": [{"type": "command", "command": "python3 tools/claude_hook/noether_guard.py --require-verify"}]}]}}
"""

import json
import os
import re
import shlex
import subprocess
import sys
import time
import hashlib
import datetime

OPERATORS = set("();<>|&")
SEPARATORS = {";", "&&", "||", "|", "&", "(", ")", "|&", ";;"}
WRAPPERS = {"sudo", "env", "command", "time", "nohup", "exec", "nice", "stdbuf", "setsid", "builtin", "xargs"}
SHELLS = {"bash", "sh", "zsh", "dash", "ksh"}
NULL_TARGETS = {"/dev/null", "/dev/stdout", "/dev/stderr", "/dev/tty"}

# commands whose non-option arguments are all written/removed
WRITE_ALL_ARGS = {"rm", "rmdir", "touch", "mkdir", "truncate", "chmod", "chown", "chgrp", "unlink", "shred", "mkfifo", "mknod", "tee"}
# commands whose LAST argument (or -t DIR) is the destination
WRITE_LAST_ARG = {"cp", "mv", "install", "ln", "rsync"}

WEAKENING_FLAGS = {"--no-sandbox", "--unsandboxed", "--no-seal", "--insecure", "--host", "--no-isolation",
                   "--allow-unsandboxed", "--weaker-sandbox", "--disable-sandbox", "--sandbox=off", "--sandbox=none",
                   "--sandbox=false", "--sandbox=0"}
WEAKENING_ENV = re.compile(
    r"^(NOETHER_(?:NO_?SANDBOX|UNSANDBOXED|SANDBOX_OFF|DISABLE_SANDBOX|ALLOW_UNSANDBOXED)|NOETHER_SANDBOX(?:_MODE)?)=(.*)$")
STRICT_ENV_VALUES = {"bwrap-fs", "linux-bwrap-fs-net-pid", "linux-bwrap-fs-net-pid+prlimit", "strict", "on", "1", "true"}

CERT_NAME = re.compile(r"(?:^|/)[^/]*cert[^/]*\.json$|(?:^|/)certs?/[^/]+\.json$", re.I)


class Deny(Exception):
    pass


# --------------------------------------------------------------------------- shell parsing

_HEREDOC = re.compile(r"(<<-?\s*)(['\"]?)([A-Za-z_][A-Za-z0-9_]*)\2([^\n]*)\n.*?\n\s*\3[ \t]*(?=\n|$)", re.S)


def strip_heredocs(cmd):
    """Drop heredoc bodies (they are data, not commands); keep the introducing line."""
    return _HEREDOC.sub(lambda m: m.group(1) + m.group(3) + m.group(4), cmd)


def tokenize(cmd):
    lex = shlex.shlex(cmd.replace("\n", " ; "), posix=True, punctuation_chars=True)
    lex.whitespace_split = True
    lex.commenters = ""
    try:
        return list(lex)
    except ValueError as e:  # unbalanced quotes etc.: cannot be analysed -> refuse
        raise Deny("unparseable shell command (%s); refusing to guess" % e)


def is_operator(tok):
    return bool(tok) and all(c in OPERATORS for c in tok)


def split_segments(tokens):
    segs, cur = [], []
    for t in tokens:
        if is_operator(t) and t in SEPARATORS:
            if cur:
                segs.append(cur)
            cur = []
        else:
            cur.append(t)
    if cur:
        segs.append(cur)
    return segs


def pull_redirections(seg):
    """Return (args, [write targets]). Input redirections (<) are dropped."""
    args, targets, i = [], [], 0
    while i < len(seg):
        t = seg[i]
        if is_operator(t) and ">" in t:
            if i + 1 < len(seg):
                tgt = seg[i + 1]
                if t.endswith("&") and (tgt.isdigit() or tgt == "-"):
                    pass  # 2>&1 style fd duplication
                else:
                    targets.append(tgt)
                i += 2
                continue
            raise Deny("redirection without a target")
        if is_operator(t) and "<" in t:
            i += 2 if i + 1 < len(seg) and t in ("<", "<<", "<<<", "<&") else 1
            continue
        if re.fullmatch(r"\d+", t) and i + 1 < len(seg) and is_operator(seg[i + 1]) and ">" in seg[i + 1]:
            i += 1  # fd number before a redirection operator
            continue
        args.append(t)
        i += 1
    return args, targets


# --------------------------------------------------------------------------- policy

class Config:
    def __init__(self, workspaces, require_verify=False, verify_bin=None, cwd=None):
        self.workspaces = [os.path.realpath(w) for w in workspaces]
        self.require_verify = require_verify
        self.verify_bin = verify_bin
        self.cwd = cwd or os.getcwd()


def resolve(path, cwd):
    if path in NULL_TARGETS:
        return path
    if re.search(r"[$`]|\*|\?|\[", path):
        raise Deny("cannot resolve write target %r statically (variable, substitution or glob); refusing" % path)
    p = os.path.expanduser(path)
    if p.startswith("~"):
        raise Deny("cannot resolve write target %r; refusing" % path)
    if not os.path.isabs(p):
        p = os.path.join(cwd, p)
    return os.path.realpath(p)


def inside(path, roots):
    for r in roots:
        try:
            if os.path.commonpath([path, r]) == r:
                return True
        except ValueError:
            continue
    return False


def check_write(path, cfg, cwd, why):
    if path in NULL_TARGETS:
        return
    real = resolve(path, cwd)
    if not inside(real, cfg.workspaces):
        raise Deny("%s would write %s, outside the allowed workspace(s) %s" % (why, real, ", ".join(cfg.workspaces)))


def weaker_policy_reason(doc):
    """Mirror of the Go sandbox.Policy.Validate rules, for --policy files."""
    if not isinstance(doc, dict):
        return "policy is not a JSON object"
    sb = doc.get("sandbox", doc)
    if not isinstance(sb, dict):
        return "policy 'sandbox' is not an object"
    bad = []
    if sb.get("enabled", True) is not True:
        bad.append("sandbox.enabled is not true")
    if sb.get("allowUnsandboxedCommands", False):
        bad.append("allowUnsandboxedCommands")
    if sb.get("excludedCommands"):
        bad.append("excludedCommands")
    if sb.get("enableWeakerNestedSandbox", False):
        bad.append("enableWeakerNestedSandbox")
    if sb.get("autoAllowBashIfSandboxed", False):
        bad.append("autoAllowBashIfSandboxed")
    net = sb.get("network") or {}
    if isinstance(net, dict) and (net.get("allowUnixSockets") or net.get("allowAllUnixSockets") or net.get("allowLocalBinding")
                                  or net.get("allowedDomains") or net.get("httpProxyPort") or net.get("socksProxyPort")):
        bad.append("network allowances")
    return ", ".join(bad)


def is_noether(tok):
    return os.path.basename(tok) == "noether"


def find_noether_sub(args):
    """Return (index_of_subcommand, subcommand) when args invoke the noether CLI, else (None, None)."""
    for i, a in enumerate(args):
        if is_noether(a):
            for j in range(i + 1, len(args)):
                if args[j].startswith("-"):
                    continue
                return j, args[j]
            return None, None
    return None, None


def check_repair(args, env_assign, cfg, cwd, payload_unsandboxed):
    j, sub = find_noether_sub(args)
    if sub != "repair":
        return
    if payload_unsandboxed:
        raise Deny("'noether repair' requested with the sandbox disabled (dangerouslyDisableSandbox); repair must run sealed")
    for name, val in env_assign:
        if not WEAKENING_ENV.match("%s=%s" % (name, val)):
            continue
        v = val.strip().lower()
        if name in ("NOETHER_SANDBOX", "NOETHER_SANDBOX_MODE"):
            weak = v not in STRICT_ENV_VALUES  # positive switch: anything but a strict value weakens
        else:
            weak = v not in ("", "0", "false", "no", "off")  # NO_/UNSANDBOXED/... switches: truthy weakens
        if weak:
            raise Deny("'noether repair' with %s=%s would weaken or disable the sandbox" % (name, val))
    rest = args[j + 1:]
    policy = None
    apply_ = False
    files = []
    k = 0
    while k < len(rest):
        a = rest[k]
        if a in WEAKENING_FLAGS or a.lower() in WEAKENING_FLAGS:
            raise Deny("'noether repair %s' would run unsandboxed or in a weaker sandbox" % a)
        if a == "--policy" and k + 1 < len(rest):
            policy = rest[k + 1]
            k += 2
            continue
        if a.startswith("--policy="):
            policy = a.split("=", 1)[1]
        elif a == "--apply":
            apply_ = True
        elif not a.startswith("-"):
            files.append(a)
        k += 1
    if policy is not None:
        p = resolve(policy, cwd)
        try:
            with open(p, "r", encoding="utf-8") as fh:
                doc = json.load(fh)
        except (OSError, ValueError) as e:
            raise Deny("cannot read the --policy file %s (%s); refusing" % (p, e))
        why = weaker_policy_reason(doc)
        if why:
            raise Deny("--policy %s is weaker than the strict sandbox policy (%s)" % (policy, why))
    if apply_:
        for f in files:
            check_write(f, cfg, cwd, "'noether repair --apply'")


def check_segment(seg, cfg, cwd, payload_unsandboxed, depth=0):
    """Check one simple command. Returns the cwd for the following segments (static cd tracking)."""
    if depth > 4:
        raise Deny("command nesting too deep to analyse")
    args, targets = pull_redirections(seg)
    for t in targets:
        check_write(t, cfg, cwd, "redirection")
    env_assign = []
    while args and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*=.*", args[0]):
        n, v = args.pop(0).split("=", 1)
        env_assign.append((n, v))
    while args and os.path.basename(args[0]) in WRAPPERS:
        w = os.path.basename(args.pop(0))
        while args and (args[0].startswith("-") or re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*=.*", args[0])):
            a = args.pop(0)
            if "=" in a and not a.startswith("-"):
                n, v = a.split("=", 1)
                env_assign.append((n, v))
        if w == "xargs":
            break
    if not args:
        return cwd
    cmd = os.path.basename(args[0])
    rest = args[1:]

    check_repair(args, env_assign, cfg, cwd, payload_unsandboxed)

    if cmd == "cd":
        if rest and not rest[0].startswith("-"):
            try:
                return resolve(rest[0], cwd)
            except Deny:
                return cwd
        return cwd
    if cmd in SHELLS or cmd == "eval":
        sub = None
        if cmd == "eval":
            sub = " ".join(rest)
        else:
            for i, a in enumerate(rest):
                if a.startswith("-") and "c" in a[1:] and not a.startswith("--") and i + 1 < len(rest):
                    sub = rest[i + 1]
                    break
        if sub is not None:
            check_command_string(sub, cfg, cwd, payload_unsandboxed, depth + 1)
        return cwd
    if cmd in ("python", "python3", "perl", "ruby", "node") and any(a in ("-c", "-e") for a in rest):
        # inline interpreter code can write anywhere; only allowed when it never opens a file for writing
        code = " ".join(rest)
        if re.search(r"open\s*\([^)]*['\"][wax+]|os\.(remove|rename|system|unlink)|shutil|subprocess|write\(|unlink|File\.write|writeFile", code):
            raise Deny("inline %s code that writes files or spawns processes cannot be proven to stay in the workspace" % cmd)
    opts_stripped = [a for a in rest if not a.startswith("-")]
    if cmd in WRITE_ALL_ARGS:
        for a in opts_stripped:
            check_write(a, cfg, cwd, cmd)
    elif cmd in WRITE_LAST_ARG:
        dest = None
        for i, a in enumerate(rest):
            if a in ("-t", "--target-directory") and i + 1 < len(rest):
                dest = rest[i + 1]
            elif a.startswith("--target-directory="):
                dest = a.split("=", 1)[1]
        if dest is not None:
            check_write(dest, cfg, cwd, cmd)
        elif opts_stripped:
            check_write(opts_stripped[-1], cfg, cwd, cmd)
        if cmd == "mv":
            for a in opts_stripped[:-1]:
                check_write(a, cfg, cwd, "mv (source is removed)")
    elif cmd in ("sed", "perl"):
        inplace = any(re.fullmatch(r"-[A-Za-z]*i[^ ]*", x) or x.startswith("--in-place") for x in rest)
        if inplace:
            pos, skip, has_script_opt = [], False, False
            for x in rest:
                if skip:
                    skip = False
                    continue
                if x in ("-e", "-f", "--expression", "--file"):
                    skip, has_script_opt = True, True
                elif not x.startswith("-"):
                    pos.append(x)
            files = pos if has_script_opt or cmd == "perl" else pos[1:]
            for x in files:
                check_write(x, cfg, cwd, cmd + " -i")
    elif cmd == "dd":
        for a in rest:
            if a.startswith("of="):
                check_write(a[3:], cfg, cwd, "dd")
    elif cmd == "curl":
        for i, a in enumerate(rest):
            if a in ("-o", "--output", "--output-dir") and i + 1 < len(rest):
                check_write(rest[i + 1], cfg, cwd, "curl")
    elif cmd == "wget":
        for i, a in enumerate(rest):
            if a in ("-O", "--output-document", "-P", "--directory-prefix") and i + 1 < len(rest):
                check_write(rest[i + 1], cfg, cwd, "wget")
    elif cmd == "find":
        paths = []
        for a in rest:
            if a.startswith("-") or a in ("(", ")", "!"):
                break
            paths.append(a)
        if "-delete" in rest:
            for p in paths or ["."]:
                check_write(p, cfg, cwd, "find -delete")
        for i, a in enumerate(rest):
            if a in ("-exec", "-execdir", "-ok", "-okdir"):
                sub = []
                for b in rest[i + 1:]:
                    if b in (";", "\\;", "+"):
                        break
                    sub.append(b)
                if sub:
                    check_segment([b for b in sub if b != "{}"] + ["{}"], cfg, cwd, payload_unsandboxed, depth + 1)
    elif cmd == "noether":
        # noether run/check/prove --cert OUT writes a certificate; fmt --write rewrites files
        for i, a in enumerate(rest):
            if a == "--cert" and i + 1 < len(rest):
                check_write(rest[i + 1], cfg, cwd, "noether --cert (output)")
            elif a.startswith("--cert="):
                check_write(a.split("=", 1)[1], cfg, cwd, "noether --cert (output)")
        if rest[:1] == ["fmt"] and "--write" in rest:
            for a in rest[1:]:
                if not a.startswith("-"):
                    check_write(a, cfg, cwd, "noether fmt --write")
    return cwd


def check_command_string(cmd, cfg, cwd, payload_unsandboxed, depth=0):
    cmd = strip_heredocs(cmd)
    # command substitution / process substitution hide commands: analyse their bodies too
    for m in re.finditer(r"\$\(([^()]*)\)|`([^`]*)`", cmd):
        inner = m.group(1) if m.group(1) is not None else m.group(2)
        if inner and inner.strip():
            check_command_string(inner, cfg, cwd, payload_unsandboxed, depth + 1)
    for seg in split_segments(tokenize(cmd)):
        cwd = check_segment(seg, cfg, cwd, payload_unsandboxed, depth)


# --------------------------------------------------------------------------- certificates

def cert_paths_in(cmd):
    out = []
    try:
        toks = [t for t in tokenize(strip_heredocs(cmd)) if not is_operator(t)]
    except Deny:
        return out
    for i, t in enumerate(toks):
        cand = None
        if t == "--cert" and i + 1 < len(toks):
            cand = toks[i + 1]
        elif t.startswith("--cert="):
            cand = t.split("=", 1)[1]
        elif t in ("verify-envelope", "verify-cert", "check-cert", "--envelope") and i + 1 < len(toks):
            cand = toks[i + 1]
        elif CERT_NAME.search(t):
            cand = t
        if cand and not cand.startswith("-") and cand not in out:
            out.append(cand)
    return out


def find_verify_bin(cfg):
    cands = []
    if cfg.verify_bin:
        cands.append(cfg.verify_bin)
    for w in cfg.workspaces:
        cands.append(os.path.join(w, "bin", "noether-verify"))
    here = os.path.dirname(os.path.abspath(__file__))
    cands.append(os.path.join(here, "..", "..", "bin", "noether-verify"))
    for c in cands:
        if c and os.path.isfile(c) and os.access(c, os.X_OK):
            return os.path.abspath(c)
    return None


def require_verified(cmd, cfg, cwd):
    paths = cert_paths_in(cmd)
    if not paths:
        return
    # the verifier itself is the one command that may name an unverified certificate
    try:
        segs = split_segments(tokenize(strip_heredocs(cmd)))
    except Deny:
        segs = []
    existing = []
    for p in paths:
        try:
            real = resolve(p, cwd)
        except Deny:
            raise Deny("certificate path %r cannot be resolved statically; run bin/noether-verify on it first" % p)
        if os.path.isfile(real):
            existing.append(real)
    if not existing:
        return
    if segs and all(os.path.basename(seg[0]) == "noether-verify" for seg in segs if seg):
        return
    vb = find_verify_bin(cfg)
    if not vb:
        raise Deny("certificate %s is referenced but bin/noether-verify was not found; build it (go build -o bin/noether-verify ./cmd/noether-verify) -- unverified certificates are never trusted" % existing[0])
    for real in existing:
        try:
            r = subprocess.run([vb, "--cert", real, "--json"], capture_output=True, text=True, timeout=60)
        except (OSError, subprocess.TimeoutExpired) as e:
            raise Deny("bin/noether-verify could not run on %s (%s)" % (real, e))
        if r.returncode != 0:
            raise Deny("bin/noether-verify REJECTED certificate %s (exit %d): %s" % (real, r.returncode, (r.stdout or r.stderr).strip()[:300]))


# --------------------------------------------------------------------------- entry points

FILE_TOOLS = {"Write": "file_path", "Edit": "file_path", "MultiEdit": "file_path", "NotebookEdit": "notebook_path"}


def evaluate(payload, cfg):
    """Raise Deny with a reason, or return None to allow."""
    tool = payload.get("tool_name", "")
    ti = payload.get("tool_input") or {}
    cwd = payload.get("cwd") or cfg.cwd
    if tool in FILE_TOOLS:
        p = ti.get(FILE_TOOLS[tool])
        if not p:
            raise Deny("%s without a file path" % tool)
        check_write(p, cfg, cwd, tool)
        return
    if tool != "Bash":
        return
    cmd = ti.get("command", "")
    if not cmd:
        return
    unsandboxed = bool(ti.get("dangerouslyDisableSandbox") or ti.get("sandbox") is False or payload.get("sandbox") is False)
    check_command_string(cmd, cfg, cwd, unsandboxed)
    if cfg.require_verify:
        require_verified(cmd, cfg, cwd)


def build_config(argv, payload, environ=None):
    environ = os.environ if environ is None else environ
    ws, require, vb, as_json = [], False, None, False
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == "--workspace" and i + 1 < len(argv):
            ws.append(argv[i + 1])
            i += 1
        elif a.startswith("--workspace="):
            ws.append(a.split("=", 1)[1])
        elif a == "--require-verify":
            require = True
        elif a == "--verify-bin" and i + 1 < len(argv):
            vb = argv[i + 1]
            i += 1
        elif a.startswith("--verify-bin="):
            vb = a.split("=", 1)[1]
        elif a == "--json":
            as_json = True
        i += 1
    if not ws and environ.get("NOETHER_GUARD_WORKSPACES"):
        ws = [w for w in environ["NOETHER_GUARD_WORKSPACES"].split(os.pathsep) if w]
    if not ws:
        ws = [payload.get("cwd") or environ.get("CLAUDE_PROJECT_DIR") or os.getcwd()]
    if environ.get("NOETHER_GUARD_REQUIRE_VERIFY", "").lower() in ("1", "true", "yes", "on"):
        require = True
    vb = vb or environ.get("NOETHER_VERIFY_BIN")
    return Config(ws, require, vb, payload.get("cwd")), as_json


LEDGER_ENV = "NOETHER_LEDGER"
LEDGER_DEFAULT = ".noether-ledger.jsonl"
LEDGER_MOVE = "guard"
LEDGER_ENGINE = "claude_hook"


def ledger_path(environ, cwd):
    """Mirror internal/ledger.Path(): NOETHER_LEDGER (off/none/0/empty disables), default .noether-ledger.jsonl.
    The Go CLI resolves a relative path against its process cwd; the hook uses the tool call's cwd."""
    if LEDGER_ENV in environ:
        v = environ[LEDGER_ENV].strip()
        if v == "" or v.lower() in ("off", "none") or v == "0":
            return None
    else:
        v = LEDGER_DEFAULT
    if not os.path.isabs(v):
        v = os.path.join(cwd or os.getcwd(), v)
    return v


def ledger_target(payload):
    tool = payload.get("tool_name", "") if isinstance(payload, dict) else ""
    ti = (payload.get("tool_input") or {}) if isinstance(payload, dict) else {}
    if not isinstance(ti, dict):
        ti = {}
    label = "guard:%s" % (tool or "unknown")
    path = ti.get(FILE_TOOLS[tool]) if tool in FILE_TOOLS else None
    if isinstance(path, str) and path:
        label += ":" + path
    return label


def record_decision(payload, allowed, reason, started, environ=None, error_code=None):
    """Append one decision to the Level 1 move ledger using the Go ledger.Entry JSON format. Best-effort."""
    try:
        environ = os.environ if environ is None else environ
        cwd = payload.get("cwd") if isinstance(payload, dict) else None
        path = ledger_path(environ, cwd)
        if not path:
            return
        subject = json.dumps(payload.get("tool_input") if isinstance(payload, dict) else None, sort_keys=True)
        now = datetime.datetime.now(datetime.timezone.utc)
        entry = {
            "timestamp_utc": now.strftime("%Y-%m-%dT%H:%M:%S.%f") + "000Z",
            "move": LEDGER_MOVE,
            "target": ledger_target(payload),
            "source_sha256": hashlib.sha256(subject.encode("utf-8")).hexdigest(),
            "engine": LEDGER_ENGINE,
            "status": "UNKNOWN" if allowed else "REFUTED",
            "exit_code": 0 if allowed else 2,
            "elapsed_ms": round((time.monotonic() - started) * 1000.0, 3),
        }
        if not allowed:
            entry["error_code"] = error_code or "GUARD_DENY"
            entry["hint"] = (reason or "")[:300]
        d = os.path.dirname(path)
        if d:
            os.makedirs(d, exist_ok=True)
        line = (json.dumps(entry, separators=(",", ":")) + "\n").encode("utf-8")
        fd = os.open(path, os.O_CREAT | os.O_APPEND | os.O_WRONLY, 0o644)
        try:
            os.write(fd, line)  # single O_APPEND write, like the Go side
        finally:
            os.close(fd)
    except Exception:
        pass  # recording never changes the decision


def main(argv=None, stdin=None, stderr=None, stdout=None):
    started = time.monotonic()
    argv = sys.argv[1:] if argv is None else argv
    stdin = stdin or sys.stdin
    stderr = stderr or sys.stderr
    stdout = stdout or sys.stdout
    try:
        payload = json.load(stdin)
    except ValueError as e:
        print("noether_guard: invalid JSON input: %s" % e, file=stderr)
        record_decision({}, False, "invalid JSON input: %s" % e, started, error_code="GUARD_ERROR")
        return 2  # fail closed
    cfg, as_json = build_config(argv, payload)
    try:
        evaluate(payload, cfg)
    except Deny as d:
        msg = "noether_guard DENY: %s" % d
        record_decision(payload, False, str(d), started)
        if as_json:
            print(json.dumps({"hookSpecificOutput": {"hookEventName": "PreToolUse", "permissionDecision": "deny",
                                                    "permissionDecisionReason": msg}}), file=stdout)
            return 0
        print(msg, file=stderr)
        return 2
    except Exception as e:  # any unexpected analysis failure denies (fail closed)
        record_decision(payload, False, "%s: %s" % (type(e).__name__, e), started, error_code="GUARD_ERROR")
        print("noether_guard DENY: internal error while analysing the command (%s: %s)" % (type(e).__name__, e), file=stderr)
        return 2
    record_decision(payload, True, "", started)
    return 0


if __name__ == "__main__":
    sys.exit(main())
