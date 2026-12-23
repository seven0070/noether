package registry

import (
	"encoding/hex"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"testing"

	"crypto/ed25519"

	"noether/internal/kernel"
)

func readIndex(t *testing.T, r *Registry) []byte {
	t.Helper()
	b, err := os.ReadFile(filepath.Join(r.Dir(), "index.json"))
	if err != nil {
		t.Fatal(err)
	}
	return b
}

func writeIndex(t *testing.T, r *Registry, b []byte) {
	t.Helper()
	if err := os.WriteFile(filepath.Join(r.Dir(), "index.json"), b, 0o644); err != nil {
		t.Fatal(err)
	}
}

func editIndex(t *testing.T, r *Registry, f func(m map[string]any)) {
	t.Helper()
	var m map[string]any
	if err := json.Unmarshal(readIndex(t, r), &m); err != nil {
		t.Fatal(err)
	}
	f(m)
	b, _ := json.MarshalIndent(m, "", "  ")
	writeIndex(t, r, b)
}

func copyDir(t *testing.T, src, dst string) {
	t.Helper()
	if err := os.MkdirAll(dst, 0o755); err != nil {
		t.Fatal(err)
	}
	ents, err := os.ReadDir(src)
	if err != nil {
		t.Fatal(err)
	}
	for _, e := range ents {
		if e.IsDir() {
			copyDir(t, filepath.Join(src, e.Name()), filepath.Join(dst, e.Name()))
			continue
		}
		b, err := os.ReadFile(filepath.Join(src, e.Name()))
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dst, e.Name()), b, 0o644); err != nil {
			t.Fatal(err)
		}
	}
}

func publish2(t *testing.T) (r *Registry, pub ed25519.PublicKey, priv ed25519.PrivateKey, old []byte, e1, e2 Entry) {
	t.Helper()
	r = open(t)
	pub, priv = keys(t)
	var err error
	if e1, err = r.Publish(mkPkg(t, "alpha", "println(1)\n", kernel.StatusProved), priv); err != nil {
		t.Fatal(err)
	}
	old = readIndex(t, r) // signed index at sequence 1
	if e2, err = r.Publish(mkPkg(t, "beta", "println(2)\n", kernel.StatusProved), priv); err != nil {
		t.Fatal(err)
	}
	return
}

func TestSequenceIsMonotonicAndSigned(t *testing.T) {
	r, pub, _, _, _, _ := publish2(t)
	var ix index
	if err := json.Unmarshal(readIndex(t, r), &ix); err != nil {
		t.Fatal(err)
	}
	if ix.Schema != IndexSchemaV2 || ix.Head == nil || ix.Head.Seq != 2 || ix.Head.Count != 2 {
		t.Fatalf("unexpected head: %+v", ix.Head)
	}
	rep, err := r.VerifyAll(pub)
	if err != nil || rep.Seq != 2 {
		t.Fatalf("VerifyAll: seq=%v err=%v", rep, err)
	}
	if r.PinPath() == "" || filepath.Dir(r.PinPath()) == r.Dir() {
		t.Fatalf("pin must live outside the registry directory, got %q", r.PinPath())
	}
	// Tampering the sequence number breaks the head signature.
	orig := readIndex(t, r)
	editIndex(t, r, func(m map[string]any) { m["head"].(map[string]any)["seq"] = float64(99) })
	if _, err := r.VerifyAll(pub); !errors.Is(err, ErrBadSignature) {
		t.Fatalf("seq edit: want ErrBadSignature, got %v", err)
	}
	writeIndex(t, r, orig)
	if _, err := r.VerifyAll(pub); err != nil {
		t.Fatal(err)
	}
}

func TestRollbackToOlderSignedIndexIsRejected(t *testing.T) {
	r, pub, priv, old, _, _ := publish2(t)
	if _, err := r.VerifyAll(pub); err != nil { // pin is at seq 2
		t.Fatal(err)
	}
	writeIndex(t, r, old) // a genuine, correctly signed, but OLDER index
	if _, err := r.VerifyAll(pub); !errors.Is(err, ErrRollback) {
		t.Fatalf("VerifyAll on an older signed index: want ErrRollback, got %v", err)
	}
	if _, err := r.Install("alpha", "", pub); !errors.Is(err, ErrRollback) {
		t.Fatalf("Install on an older signed index: want ErrRollback, got %v", err)
	}
	if _, err := r.Publish(mkPkg(t, "gamma", "println(3)\n", kernel.StatusProved), priv); !errors.Is(err, ErrRollback) {
		t.Fatalf("Publish on an older signed index: want ErrRollback, got %v", err)
	}
	// a fresh handle with the same pin file is equally unforgiving
	r2, err := Open(r.Dir(), WithVerifier(verifierBin), RequireExternalVerifier())
	if err != nil {
		t.Fatal(err)
	}
	if _, err := r2.Install("alpha", "", pub); !errors.Is(err, ErrRollback) {
		t.Fatalf("new handle: want ErrRollback, got %v", err)
	}
}

func TestRestoredBackupDirectoryDoesNotResetPin(t *testing.T) {
	r := open(t)
	pub, priv := keys(t)
	if _, err := r.Publish(mkPkg(t, "alpha", "println(1)\n", kernel.StatusProved), priv); err != nil {
		t.Fatal(err)
	}
	bak := filepath.Join(t.TempDir(), "bak")
	copyDir(t, r.Dir(), bak)
	if _, err := r.Publish(mkPkg(t, "beta", "println(2)\n", kernel.StatusProved), priv); err != nil {
		t.Fatal(err)
	}
	if _, err := r.VerifyAll(pub); err != nil {
		t.Fatal(err)
	}
	// attacker swaps the whole directory for the older backup (index AND blobs), leaving the sibling pin alone
	if err := os.RemoveAll(r.Dir()); err != nil {
		t.Fatal(err)
	}
	copyDir(t, bak, r.Dir())
	if _, err := r.VerifyAll(pub); !errors.Is(err, ErrRollback) {
		t.Fatalf("restored older directory: want ErrRollback, got %v", err)
	}
	// An operator who really means it can reset the pin.
	if err := r.ResetPin(); err != nil {
		t.Fatal(err)
	}
	if _, err := r.VerifyAll(pub); err != nil {
		t.Fatalf("after ResetPin the older (valid) registry is accepted: %v", err)
	}
}

func TestSameSequenceForkIsRejected(t *testing.T) {
	r, pub, priv, _, _, _ := publish2(t) // seq 2: alpha, beta
	other := open(t)                     // an unrelated registry that reached seq 2 with the same key
	if _, err := other.Publish(mkPkg(t, "alpha", "println(1)\n", kernel.StatusProved), priv); err != nil {
		t.Fatal(err)
	}
	if _, err := other.Publish(mkPkg(t, "evil", "println(66)\n", kernel.StatusProved), priv); err != nil {
		t.Fatal(err)
	}
	if _, err := r.VerifyAll(pub); err != nil {
		t.Fatal(err)
	}
	writeIndex(t, r, readIndex(t, other))
	if _, err := r.VerifyAll(pub); !errors.Is(err, ErrRollback) && !errors.Is(err, ErrDeleted) {
		t.Fatalf("same-seq fork must be rejected (rollback/deleted), got %v", err)
	}
}

func TestDeletedEntryIsRejected(t *testing.T) {
	t.Run("entry_removed_from_index_keeping_head", func(t *testing.T) {
		r, pub, _, _, _, _ := publish2(t)
		if _, err := r.VerifyAll(pub); err != nil {
			t.Fatal(err)
		}
		editIndex(t, r, func(m map[string]any) { m["entries"] = m["entries"].([]any)[:1] })
		for name, f := range map[string]func() error{
			"VerifyAll": func() error { _, err := r.VerifyAll(pub); return err },
			"Install":   func() error { _, err := r.Install("alpha", "", pub); return err },
		} {
			if err := f(); !errors.Is(err, ErrDeleted) {
				t.Errorf("%s: want ErrDeleted, got %v", name, err)
			}
		}
	})
	t.Run("entry_removed_and_count_edited", func(t *testing.T) {
		r, pub, _, _, _, _ := publish2(t)
		editIndex(t, r, func(m map[string]any) {
			m["entries"] = m["entries"].([]any)[:1]
			m["head"].(map[string]any)["count"] = float64(1)
		})
		if _, err := r.VerifyAll(pub); !errors.Is(err, ErrBadSignature) {
			t.Fatalf("head edit must break the signature, got %v", err)
		}
	})
	t.Run("key_holder_silently_drops_entry_without_tombstone", func(t *testing.T) {
		r, pub, priv, _, _, _ := publish2(t)
		if _, err := r.VerifyAll(pub); err != nil {
			t.Fatal(err)
		}
		ix, _, err := r.loadIndexFile()
		if err != nil {
			t.Fatal(err)
		}
		ix.Entries = ix.Entries[:1] // no tombstone
		// The attacker's commit must not touch the VICTIM's pin: snapshot it and put it back.
		pinBytes, err := os.ReadFile(r.PinPath())
		if err != nil {
			t.Fatal(err)
		}
		if err := r.commitLocked(ix, priv); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(r.PinPath(), pinBytes, 0o644); err != nil {
			t.Fatal(err)
		}
		// the new index is perfectly signed and has a HIGHER sequence, but beta vanished
		if _, err := r.VerifyAll(pub); !errors.Is(err, ErrDeleted) {
			t.Fatalf("silent drop: want ErrDeleted, got %v", err)
		}
	})
	t.Run("blob_deleted", func(t *testing.T) {
		r, pub, _, _, _, e2 := publish2(t)
		if err := os.Remove(filepath.Join(r.Dir(), "blobs", e2.Digest+".pkg.json")); err != nil {
			t.Fatal(err)
		}
		rep, err := r.VerifyAll(pub)
		if !errors.Is(err, ErrDeleted) || rep == nil || rep.Entries[1].OK {
			t.Fatalf("deleted blob: want ErrDeleted, got %v", err)
		}
		if _, err := r.Install("beta", "", pub); !errors.Is(err, ErrDeleted) {
			t.Fatalf("Install of deleted blob: want ErrDeleted, got %v", err)
		}
	})
	t.Run("index_deleted", func(t *testing.T) {
		r, pub, _, _, _, _ := publish2(t)
		if err := os.Remove(filepath.Join(r.Dir(), "index.json")); err != nil {
			t.Fatal(err)
		}
		if _, err := r.VerifyAll(pub); !errors.Is(err, ErrDeleted) {
			t.Fatalf("deleted index: want ErrDeleted, got %v", err)
		}
	})
}

func TestSignedRemovalIsATombstoneNotADeletion(t *testing.T) {
	r, pub, priv, old, _, _ := publish2(t)
	if err := r.Remove("beta", "1.0.1", "superseded", priv); err != nil {
		t.Fatal(err)
	}
	rep, err := r.VerifyAll(pub)
	if err != nil || rep.Seq != 3 || len(rep.Entries) != 1 || len(rep.Orphans) != 1 {
		t.Fatalf("after Remove: %+v %v", rep, err)
	}
	if _, err := r.Install("beta", "1.0.1", pub); !errors.Is(err, ErrNotFound) {
		t.Fatalf("removed entry must be not found, got %v", err)
	}
	if _, err := r.Install("alpha", "", pub); err != nil {
		t.Fatal(err)
	}
	if err := r.Remove("nope", "1.0.1", "", priv); !errors.Is(err, ErrNotFound) {
		t.Fatalf("remove unknown: %v", err)
	}
	// replaying the pre-removal index (which still lists beta) is a rollback
	writeIndex(t, r, old)
	if _, err := r.VerifyAll(pub); !errors.Is(err, ErrRollback) {
		t.Fatalf("replay of pre-removal index: want ErrRollback, got %v", err)
	}
}

func TestDowngradeToLegacyV1IndexIsRejected(t *testing.T) {
	r, pub, _, _, _, _ := publish2(t)
	if _, err := r.VerifyAll(pub); err != nil {
		t.Fatal(err)
	}
	editIndex(t, r, func(m map[string]any) {
		m["schema"] = IndexSchema
		delete(m, "head")
		delete(m, "tombstones")
		m["entries"] = m["entries"].([]any)[:1]
	})
	if _, err := r.VerifyAll(pub); !errors.Is(err, ErrRollback) {
		t.Fatalf("v1 downgrade: want ErrRollback, got %v", err)
	}
}

func TestLegacyV1IndexStillReadableAndUpgradesOnPublish(t *testing.T) {
	// Build a v1-shaped index by publishing, then stripping the head: with no pin yet it is accepted
	// (trust on first use), and the next Publish upgrades it to v2 with sequence 1.
	r := open(t)
	pub, priv := keys(t)
	if _, err := r.Publish(mkPkg(t, "alpha", "println(1)\n", kernel.StatusProved), priv); err != nil {
		t.Fatal(err)
	}
	editIndex(t, r, func(m map[string]any) {
		m["schema"] = IndexSchema
		delete(m, "head")
	})
	if err := r.ResetPin(); err != nil {
		t.Fatal(err)
	}
	rep, err := r.VerifyAll(pub)
	if err != nil || len(rep.Entries) != 1 {
		t.Fatalf("legacy index must verify: %v", err)
	}
	if _, err := r.Publish(mkPkg(t, "beta", "println(2)\n", kernel.StatusProved), priv); err != nil {
		t.Fatal(err)
	}
	rep, err = r.VerifyAll(pub)
	if err != nil || len(rep.Entries) != 2 || rep.Seq != 1 {
		t.Fatalf("after upgrade: %+v %v", rep, err)
	}
}

func TestKeyRevocation(t *testing.T) {
	r, pub, priv, _, _, _ := publish2(t)
	if err := r.Revoke("zz", "bad id"); !errors.Is(err, ErrBadKey) {
		t.Fatalf("bad key id: %v", err)
	}
	if err := r.Revoke(KeyID(pub), "compromised"); err != nil {
		t.Fatal(err)
	}
	if _, err := r.Install("alpha", "", pub); !errors.Is(err, ErrKeyRevoked) {
		t.Fatalf("Install with revoked key: want ErrKeyRevoked, got %v", err)
	}
	if _, err := r.VerifyAll(pub); !errors.Is(err, ErrKeyRevoked) {
		t.Fatalf("VerifyAll with revoked key: want ErrKeyRevoked, got %v", err)
	}
	if _, err := r.Publish(mkPkg(t, "gamma", "println(3)\n", kernel.StatusProved), priv); !errors.Is(err, ErrKeyRevoked) {
		t.Fatalf("Publish with revoked key: want ErrKeyRevoked, got %v", err)
	}
	if err := r.Remove("alpha", "1.0.1", "", priv); !errors.Is(err, ErrKeyRevoked) {
		t.Fatalf("Remove with revoked key: want ErrKeyRevoked, got %v", err)
	}
	// persists in the pin file, so it survives a re-open and cannot be rolled back with the index
	r2, err := Open(r.Dir(), WithVerifier(verifierBin), RequireExternalVerifier())
	if err != nil {
		t.Fatal(err)
	}
	if _, err := r2.Install("alpha", "", pub); !errors.Is(err, ErrKeyRevoked) {
		t.Fatalf("revocation must persist: %v", err)
	}
	// other keys are unaffected by the revocation (they just fail the signature check)
	other, _ := keys(t)
	if _, err := r2.Install("alpha", "", other); !errors.Is(err, ErrBadSignature) {
		t.Fatalf("unrevoked foreign key: want ErrBadSignature, got %v", err)
	}
	// in-memory revocation option
	r3 := open(t, WithRevokedKeys(KeyID(pub)))
	if _, err := r3.Publish(mkPkg(t, "x", "println(9)\n", kernel.StatusProved), priv); !errors.Is(err, ErrKeyRevoked) {
		t.Fatalf("WithRevokedKeys: %v", err)
	}
	// WithoutPin cannot persist revocations
	if err := open(t, WithoutPin()).Revoke(KeyID(pub), ""); err == nil {
		t.Fatal("Revoke without a pin file must be refused")
	}
}

func TestPinFileCorruptionFailsClosed(t *testing.T) {
	r, pub, _, _, _, _ := publish2(t)
	if err := os.WriteFile(r.PinPath(), []byte("{garbage"), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := r.VerifyAll(pub); err == nil {
		t.Fatal("a corrupt pin must not silently disable rollback protection")
	}
}

func TestHeadSignatureIsBoundToTheKey(t *testing.T) {
	r, _, _, _, _, _ := publish2(t)
	var ix index
	_ = json.Unmarshal(readIndex(t, r), &ix)
	if sig, err := hex.DecodeString(ix.Head.Signature); err != nil || len(sig) != ed25519.SignatureSize {
		t.Fatalf("head signature malformed: %v", err)
	}
	other, _ := keys(t)
	if _, err := r.VerifyAll(other); !errors.Is(err, ErrBadSignature) {
		t.Fatalf("foreign key must fail the head signature, got %v", err)
	}
}
