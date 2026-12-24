"""Integration tests wiring abstra-strat directly to Noether TCB, Mutant Super-Linux, and Mega Swarm."""

import json
from pathlib import Path

import pytest

from src.noether_bridge import (
    DEFAULT_CERT_PATH,
    admit_to_mutant,
    run_noether_compounding_cycle,
    verify_noether_cert,
)
from src.self_modify import ImmutableTargetError, apply_self_modification


def _write_tampered_cert(tmp_path: Path) -> Path:
    raw = DEFAULT_CERT_PATH.read_text(encoding="utf-8")
    tampered = raw.replace('"lower_bound": "4"', '"lower_bound": "999"', 1)
    bad = tmp_path / "tampered.cert.json"
    bad.write_text(tampered, encoding="utf-8")
    return bad


def test_noether_verify_accepts_valid_and_rejects_tampered_cert(tmp_path: Path) -> None:
    good = verify_noether_cert(DEFAULT_CERT_PATH)
    assert good["valid"] is True
    assert good["status"] == "PROVED"

    bad = verify_noether_cert(_write_tampered_cert(tmp_path))
    assert bad["valid"] is False


def test_noether_mutant_admits_valid_and_quarantines_tampered(tmp_path: Path) -> None:
    ok_res = admit_to_mutant(DEFAULT_CERT_PATH, tmp_path / "mutant_ok")
    assert ok_res["admitted"] is True
    assert ok_res["quarantined"] is False
    assert ok_res["audit_valid"] is True

    bad_res = admit_to_mutant(_write_tampered_cert(tmp_path), tmp_path / "mutant_bad")
    assert bad_res["admitted"] is False
    assert bad_res["quarantined"] is True
    assert bad_res["audit_valid"] is True


def test_self_modify_blocks_noether_bridge(tmp_path: Path) -> None:
    (tmp_path / "src").mkdir(parents=True)
    (tmp_path / "src" / "noether_bridge.py").write_text("# immutable bridge\n", encoding="utf-8")
    with pytest.raises(ImmutableTargetError):
        apply_self_modification("src/noether_bridge.py", "# tampered\n", repo_root=tmp_path)


def test_full_noether_compounding_cycle_with_megaswarm(tmp_path: Path) -> None:
    receipt = run_noether_compounding_cycle(
        tmp_path / "cycle",
        generations=3,
        cert_path=DEFAULT_CERT_PATH,
        run_megaswarm=True,
    )
    assert receipt["held_out_score"] == 1.0
    assert len(receipt["reused_abstractions"]) >= 1
    assert receipt["noether_tcb_valid"] is True
    assert receipt["mutant_admitted"] is True
    assert receipt["mutant_audit_valid"] is True
    assert receipt["megaswarm_healthy"] is True
    assert len(receipt["receipt_sha256"]) == 64

    receipt_file = Path(receipt["receipt_path"])
    assert receipt_file.exists()
    persisted = json.loads(receipt_file.read_text(encoding="utf-8"))
    assert persisted["receipt_sha256"] == receipt["receipt_sha256"]
