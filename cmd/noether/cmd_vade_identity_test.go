package main

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestVADEIdentityAndSwarmNetCLI(t *testing.T) {
	origStderr := os.Stderr
	r, w, _ := os.Pipe()
	os.Stderr = w
	code := cmdVADE([]string{"help"})
	_ = w.Close()
	os.Stderr = origStderr
	var helpBuf bytes.Buffer
	_, _ = helpBuf.ReadFrom(r)
	if code != 0 || !strings.Contains(helpBuf.String(), "identity-keygen") || !strings.Contains(helpBuf.String(), "swarm-net") {
		t.Fatalf("expected identity-keygen and swarm-net in usage, code=%d", code)
	}

	home := t.TempDir()
	if code := cmdVADE([]string{"identity-keygen", "--home=" + home, "--label=cli", "--json"}); code != 0 {
		t.Fatalf("identity-keygen failed: %d", code)
	}
	if _, err := os.Stat(filepath.Join(home, "identity", "ed25519.json")); err != nil {
		t.Fatalf("expected identity key: %v", err)
	}

	code, out := captureStdoutForVADEDistTest(t, func() int {
		return cmdVADE([]string{
			"identity-sign",
			"--home=" + home,
			"--kind=human_gate_promotion",
			"--payload=promote-helper",
			"--subject=abc",
			"--approver=alice",
			"--verifier=lean-4.37.1",
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("identity-sign failed: %d %s", code, out)
	}
	attPath := filepath.Join(home, "att.json")
	if err := os.WriteFile(attPath, []byte(out), 0o644); err != nil {
		t.Fatalf("write attestation: %v", err)
	}
	if code := cmdVADE([]string{"identity-verify", "--attestation=" + attPath, "--json"}); code != 0 {
		t.Fatalf("identity-verify failed: %d", code)
	}

	var att map[string]any
	if err := json.Unmarshal([]byte(out), &att); err != nil {
		t.Fatalf("parse attestation: %v", err)
	}
	att["approver"] = "mallory"
	tampered, _ := json.Marshal(att)
	tamperPath := filepath.Join(home, "att-tampered.json")
	if err := os.WriteFile(tamperPath, tampered, 0o644); err != nil {
		t.Fatalf("write tampered: %v", err)
	}
	if code := cmdVADE([]string{"identity-verify", "--attestation=" + tamperPath}); code == 0 {
		t.Fatal("expected tampered attestation to fail verification")
	}

	if code := cmdVADE([]string{"ledger-verify", "--home=" + home, "--json"}); code != 0 {
		t.Fatalf("ledger-verify empty home failed: %d", code)
	}

	swarmHome := t.TempDir()
	code, out = captureStdoutForVADEDistTest(t, func() int {
		return cmdVADE([]string{
			"swarm-net",
			"--home=" + swarmHome,
			"--workers=3",
			"--lease-ms=250",
			"--die-worker=worker-00",
			"--verify-lean=false",
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("swarm-net failed: %d %s", code, out)
	}
	if !strings.Contains(out, `"merged": true`) && !strings.Contains(out, `"merged":true`) {
		t.Fatalf("expected merged swarm-net status, got %s", out)
	}
}
