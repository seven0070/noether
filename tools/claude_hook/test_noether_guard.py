#!/usr/bin/env python3
"""Tests for noether_guard.py (stdlib unittest). Run: python3 -m unittest discover -s tools/claude_hook"""

import io
import json
import os
import stat
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import noether_guard as g  # noqa: E402

REPO = os.path.realpath(os.path.join(HERE, "..", ".."))


class Base(unittest.TestCase):
    def setUp(self):
        self._td = tempfile.TemporaryDirectory()
        self.addCleanup(self._td.cleanup)
        self.ws = os.path.realpath(self._td.name)
        self.outside = tempfile.TemporaryDirectory()
        self.addCleanup(self.outside.cleanup)
        self.out = os.path.realpath(self.outside.name)
        # keep decision records out of the repo ledger: point the Level 1 ledger at a temp file
        self.ledger = os.path.join(self.ws, "ledger", "moves.jsonl")
        _old = os.environ.get("NOETHER_LEDGER")
        os.environ["NOETHER_LEDGER"] = self.ledger
        self.addCleanup(lambda: os.environ.__setitem__("NOETHER_LEDGER", _old) if _old is not None else os.environ.pop("NOETHER_LEDGER", None))

    def cfg(self, **kw):
        return g.Config([self.ws], cwd=self.ws, **kw)

    def bash(self, command, cfg=None, **ti):
        payload = {"tool_name": "Bash", "cwd": self.ws, "tool_input": dict(command=command, **ti)}
        return g.evaluate(payload, cfg or self.cfg())

    def allow(self, command, **kw):
        try:
            self.bash(command, **kw)
        except g.Deny as d:
            self.fail("should be allowed: %r (%s)" % (command, d))

    def deny(self, command, needle=None, **kw):
        with self.assertRaises(g.Deny, msg="should be denied: %r" % command) as cm:
            self.bash(command, **kw)
        if needle:
            self.assertIn(needle, str(cm.exception))


class RepairSandbox(Base):
    def test_sealed_repair_is_allowed(self):
        self.allow("./bin/noether repair x.noe")
        self.allow("./bin/noether repair x.noe --suggest")
        self.allow("go run ./cmd/noether repair x.noe")
        self.allow("NOETHER_LEDGER=off ./bin/noether repair x.noe --apply")

    def test_dangerously_disable_sandbox_is_denied(self):
        self.deny("./bin/noether repair x.noe", "sandbox disabled", dangerouslyDisableSandbox=True)
        # unrelated commands are not blocked by that flag
        self.allow("ls", dangerouslyDisableSandbox=True)

    def test_weakening_flags_and_env_are_denied(self):
        for c in ("./bin/noether repair x.noe --no-sandbox", "./bin/noether repair --unsandboxed x.noe",
                  "./bin/noether repair x.noe --sandbox=off", "./bin/noether repair x.noe --no-seal"):
            self.deny(c, "unsandboxed or in a weaker sandbox")
        self.deny("NOETHER_SANDBOX=off ./bin/noether repair x.noe", "weaken or disable")
        self.deny("env NOETHER_SANDBOX_MODE=tempdir-fallback ./bin/noether repair x.noe", "weaken or disable")
        self.deny("NOETHER_NO_SANDBOX=1 ./bin/noether repair x.noe", "weaken or disable")
        self.deny("bash -c 'NOETHER_SANDBOX=off ./bin/noether repair x.noe'", "weaken or disable")

    def test_weaker_policy_file_is_denied(self):
        weak = {"sandbox": {"allowUnsandboxedCommands": True}}
        with open(os.path.join(self.ws, "weak.json"), "w") as f:
            json.dump(weak, f)
        self.deny("./bin/noether repair x.noe --policy weak.json", "weaker than the strict")
        self.deny("./bin/noether repair x.noe --policy=weak.json", "weaker than the strict")
        for key, val in (("excludedCommands", ["noether"]), ("enableWeakerNestedSandbox", True), ("enabled", False),
                         ("network", {"allowedDomains": ["example.com"]})):
            with open(os.path.join(self.ws, "w2.json"), "w") as f:
                json.dump({"sandbox": {key: val}}, f)
            self.deny("./bin/noether repair x.noe --policy w2.json", "weaker than the strict")
        with open(os.path.join(self.ws, "strict.json"), "w") as f:
            json.dump({"sandbox": {"enabled": True, "allowUnsandboxedCommands": False, "excludedCommands": [],
                                   "enableWeakerNestedSandbox": False, "network": {"allowedDomains": []}}}, f)
        self.allow("./bin/noether repair x.noe --policy strict.json")
        self.deny("./bin/noether repair x.noe --policy missing.json", "cannot read")

    def test_apply_outside_workspace_is_denied(self):
        self.deny("./bin/noether repair %s/x.noe --apply" % self.out, "outside the allowed workspace")
        self.deny("./bin/noether repair ../x.noe --apply", "outside the allowed workspace")
        self.allow("./bin/noether repair %s/x.noe" % self.out)  # dry run writes nothing


class WritesOutsideWorkspace(Base):
    def test_inside_is_allowed(self):
        for c in ("echo hi > out.txt", "echo hi >> sub/out.txt", "cat a | tee b.txt", "cd sub && touch f", "cp a b",
                  "rm -rf build/", "mkdir -p x/y", "sed -i s/a/b/ f.noe", "sed -i -e 's/$/x/' f.noe",
                  "bash -c 'echo hi > f'", "echo hi > /dev/null", "ls 2>&1 | head", "go test ./... 2>/dev/null",
                  "mv a b", "dd if=a of=b", "echo x > %s/inside.txt" % self.ws, "find . -name '*.go'",
                  "cat <<EOF > notes.md\nsome > text; rm -rf /\nEOF"):
            self.allow(c)

    def test_outside_is_denied(self):
        for c in ("echo hi > /etc/x", "echo hi >> %s/x" % self.out, "echo hi > ../escape", "echo > ~/x", "cat a | tee /tmp/zzz",
                  "cp a %s/b" % self.out, "cp -t %s a" % self.out, "mv a %s/" % self.out, "rm -rf /", "rm %s/f" % self.out,
                  "touch /tmp/x", "mkdir /opt/x", "sed -i s/a/b/ /etc/hosts", "dd if=a of=/dev/sda", "curl -o /tmp/x http://e",
                  "wget -O %s/x http://e" % self.out, "bash -c 'echo x > /tmp/y'", "sh -c \"touch %s/f\"" % self.out,
                  "echo $(touch /tmp/z)", "echo `touch /tmp/z`", "find / -delete", "cd /tmp && touch f",
                  "eval 'echo x > /tmp/e'", "sudo rm /var/x", "echo a && echo b > /tmp/q", "ln -s a %s/l" % self.out,
                  "noether run p.noe --cert /tmp/cert.json", "./bin/noether run p.noe --cert=%s/c.json" % self.out,
                  "python3 -c \"open('/tmp/x','w').write('1')\""):
            self.deny(c)

    def test_unresolvable_targets_fail_closed(self):
        self.deny("echo x > $HOME/x", "cannot resolve")
        self.deny("touch $TARGET", "cannot resolve")
        self.deny("rm *.noe", "cannot resolve")
        self.deny("echo 'unterminated", "unparseable")

    def test_symlink_escape_is_denied(self):
        link = os.path.join(self.ws, "link")
        os.symlink(self.out, link)
        self.deny("touch link/f", "outside the allowed workspace")
        self.deny("echo x > link/f")

    def test_write_tools(self):
        cfg = self.cfg()
        ok = {"tool_name": "Write", "cwd": self.ws, "tool_input": {"file_path": os.path.join(self.ws, "a.txt")}}
        self.assertIsNone(g.evaluate(ok, cfg))
        for tool, key in (("Write", "file_path"), ("Edit", "file_path"), ("MultiEdit", "file_path"), ("NotebookEdit", "notebook_path")):
            with self.assertRaises(g.Deny):
                g.evaluate({"tool_name": tool, "cwd": self.ws, "tool_input": {key: os.path.join(self.out, "x")}}, cfg)
        with self.assertRaises(g.Deny):
            g.evaluate({"tool_name": "Write", "cwd": self.ws, "tool_input": {"file_path": "../x"}}, cfg)
        # tools the guard does not govern are not blocked
        self.assertIsNone(g.evaluate({"tool_name": "Read", "tool_input": {"file_path": "/etc/passwd"}}, cfg))

    def test_extra_workspace(self):
        cfg = g.Config([self.ws, self.out], cwd=self.ws)
        self.assertIsNone(g.evaluate({"tool_name": "Bash", "cwd": self.ws, "tool_input": {"command": "touch %s/f" % self.out}}, cfg))


class RequireVerify(Base):
    def fake_verifier(self, rc, name="noether-verify"):
        p = os.path.join(self.ws, "bin")
        os.makedirs(p, exist_ok=True)
        path = os.path.join(p, name)
        with open(path, "w") as f:
            f.write("#!/bin/sh\necho '{\"valid\": %s}'\nexit %d\n" % ("true" if rc == 0 else "false", rc))
        os.chmod(path, os.stat(path).st_mode | stat.S_IXUSR)
        return path

    def cert(self, name="proof_cert.json"):
        p = os.path.join(self.ws, name)
        with open(p, "w") as f:
            f.write("{}")
        return p

    def test_off_by_default(self):
        self.cert()
        self.allow("cat proof_cert.json")

    def test_valid_certificate_is_allowed(self):
        self.fake_verifier(0)
        self.cert()
        self.allow("cat proof_cert.json", cfg=self.cfg(require_verify=True))

    def test_rejected_certificate_is_denied(self):
        self.fake_verifier(1)
        self.cert()
        self.deny("cat proof_cert.json", "REJECTED", cfg=self.cfg(require_verify=True))
        self.deny("./bin/noether verify-envelope proof_cert.json", "REJECTED", cfg=self.cfg(require_verify=True))

    def test_missing_verifier_fails_closed(self):
        self.cert()
        cfg = g.Config([self.ws], require_verify=True, verify_bin=os.path.join(self.ws, "nope"), cwd=self.ws)
        # no bin/noether-verify in the workspace; the repo's own binary may exist, so point nowhere else
        real = g.find_verify_bin
        g.find_verify_bin = lambda c: None
        try:
            self.deny("cat proof_cert.json", "was not found", cfg=cfg)
        finally:
            g.find_verify_bin = real

    def test_verifier_itself_and_missing_files_are_allowed(self):
        self.fake_verifier(1)
        self.cert()
        cfg = self.cfg(require_verify=True)
        self.allow("./bin/noether-verify --cert proof_cert.json", cfg=cfg)
        self.allow("cat not_yet_cert.json", cfg=cfg)  # does not exist: nothing to trust
        self.allow("ls", cfg=cfg)

    @unittest.skipUnless(os.access(os.path.join(REPO, "bin", "noether-verify"), os.X_OK), "bin/noether-verify not built")
    def test_real_verifier_rejects_a_tampered_certificate(self):
        tampered = os.path.join(REPO, "testdata", "fail", "05_tampered_rup_cert.json")
        if not os.path.exists(tampered):
            self.skipTest("fixture missing")
        cfg = g.Config([REPO], require_verify=True, cwd=REPO)
        payload = {"tool_name": "Bash", "cwd": REPO, "tool_input": {"command": "cat testdata/fail/05_tampered_rup_cert.json"}}
        with self.assertRaises(g.Deny) as cm:
            g.evaluate(payload, cfg)
        self.assertIn("REJECTED", str(cm.exception))


class Protocol(Base):
    def run_main(self, payload, argv=()):
        err, out = io.StringIO(), io.StringIO()
        rc = g.main(list(argv), stdin=io.StringIO(payload if isinstance(payload, str) else json.dumps(payload)), stderr=err, stdout=out)
        return rc, err.getvalue(), out.getvalue()

    def test_exit_codes(self):
        ok = {"tool_name": "Bash", "cwd": self.ws, "tool_input": {"command": "ls"}}
        self.assertEqual(self.run_main(ok)[0], 0)
        bad = {"tool_name": "Bash", "cwd": self.ws, "tool_input": {"command": "echo x > /etc/x"}}
        rc, err, _ = self.run_main(bad)
        self.assertEqual(rc, 2)
        self.assertIn("noether_guard DENY", err)

    def test_invalid_json_fails_closed(self):
        self.assertEqual(self.run_main("not json")[0], 2)

    def test_json_decision_mode(self):
        bad = {"tool_name": "Bash", "cwd": self.ws, "tool_input": {"command": "echo x > /etc/x"}}
        rc, _, out = self.run_main(bad, ["--json"])
        self.assertEqual(rc, 0)
        self.assertEqual(json.loads(out)["hookSpecificOutput"]["permissionDecision"], "deny")

    def test_cli_subprocess_and_workspace_env(self):
        script = os.path.join(HERE, "noether_guard.py")
        payload = json.dumps({"tool_name": "Bash", "tool_input": {"command": "touch %s/f" % self.out}})
        env = dict(os.environ, NOETHER_GUARD_WORKSPACES=self.ws + os.pathsep + self.out)
        self.assertEqual(subprocess.run([sys.executable, script], input=payload, text=True, env=env, capture_output=True).returncode, 0)
        env = dict(os.environ, NOETHER_GUARD_WORKSPACES=self.ws)
        r = subprocess.run([sys.executable, script], input=payload, text=True, env=env, capture_output=True)
        self.assertEqual(r.returncode, 2)
        self.assertIn("outside the allowed workspace", r.stderr)


class LedgerRecording(Protocol):
    KEYS = {"timestamp_utc", "move", "target", "source_sha256", "engine", "status", "exit_code", "elapsed_ms",
            "obligations", "cert_digest", "error_code", "hint"}  # the Go ledger.Entry JSON fields

    def entries(self):
        if not os.path.exists(self.ledger):
            return []
        with open(self.ledger) as f:
            return [json.loads(l) for l in f if l.strip()]

    def test_allow_and_deny_are_recorded_in_go_entry_format(self):
        self.run_main({"tool_name": "Bash", "cwd": self.ws, "tool_input": {"command": "ls"}})
        self.run_main({"tool_name": "Bash", "cwd": self.ws, "tool_input": {"command": "echo SECRET=abc > /etc/x"}})
        self.run_main({"tool_name": "Write", "cwd": self.ws, "tool_input": {"file_path": "/etc/passwd"}})
        es = self.entries()
        self.assertEqual(len(es), 3)
        for e in es:
            self.assertLessEqual(set(e), self.KEYS)
            self.assertEqual((e["move"], e["engine"]), ("guard", "claude_hook"))
            self.assertRegex(e["timestamp_utc"], r"^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d\.\d{9}Z$")
            self.assertRegex(e["source_sha256"], r"^[0-9a-f]{64}$")
            self.assertIsInstance(e["elapsed_ms"], float)
        self.assertEqual((es[0]["status"], es[0]["exit_code"]), ("UNKNOWN", 0))
        self.assertNotIn("error_code", es[0])
        self.assertEqual((es[1]["status"], es[1]["exit_code"], es[1]["error_code"]), ("REFUTED", 2, "GUARD_DENY"))
        self.assertEqual(es[2]["target"], "guard:Write:/etc/passwd")
        with open(self.ledger) as f:
            self.assertNotIn("SECRET", f.read())  # raw commands are not copied into the ledger

    def test_never_claims_a_proof_rank(self):
        for cmd in ("ls", "cat x", "echo hi > /etc/x"):
            self.run_main({"tool_name": "Bash", "cwd": self.ws, "tool_input": {"command": cmd}})
        self.assertTrue({e["status"] for e in self.entries()} <= {"UNKNOWN", "REFUTED"})

    def test_invalid_json_and_internal_error_are_recorded(self):
        self.run_main("not json")
        es = self.entries()
        self.assertEqual(es[-1]["error_code"], "GUARD_ERROR")
        self.assertEqual(es[-1]["status"], "REFUTED")

    def test_ledger_off_and_default_path(self):
        os.environ["NOETHER_LEDGER"] = "off"
        self.run_main({"tool_name": "Bash", "cwd": self.ws, "tool_input": {"command": "ls"}})
        self.assertFalse(os.path.exists(self.ledger))
        self.assertFalse(os.path.exists(os.path.join(self.ws, ".noether-ledger.jsonl")))
        del os.environ["NOETHER_LEDGER"]
        self.run_main({"tool_name": "Bash", "cwd": self.ws, "tool_input": {"command": "ls"}})
        self.assertTrue(os.path.exists(os.path.join(self.ws, ".noether-ledger.jsonl")))

    def test_unwritable_ledger_does_not_change_the_decision(self):
        os.environ["NOETHER_LEDGER"] = "/proc/nonexistent/ledger.jsonl"
        self.assertEqual(self.run_main({"tool_name": "Bash", "cwd": self.ws, "tool_input": {"command": "ls"}})[0], 0)
        self.assertEqual(self.run_main({"tool_name": "Bash", "cwd": self.ws, "tool_input": {"command": "echo x > /etc/x"}})[0], 2)


if __name__ == "__main__":
    unittest.main()
