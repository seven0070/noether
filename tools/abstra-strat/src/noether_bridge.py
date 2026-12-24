"""IMMUTABLE bridge wiring `abstra-strat` into Noether's frozen TCB, Mutant Super-Linux, and Mega Swarm.

This module is strictly read-only to `src/self_modify.py`. Every compounding abstraction
cycle can be verified by `bin/noether-verify`, admitted/audited inside `bin/noether-mutant`,
and dispatched across Noether's N×N V8 + Super-Linux Mega Swarm.
"""

from __future__ import annotations

import hashlib
import json
import subprocess
from pathlib import Path
from typing import Any

from src.library import PrimitiveLibrary
from src.loop import run_evolution_loop

NOETHER_ROOT = Path(__file__).resolve().parents[3]
DEFAULT_VERIFY_BIN = NOETHER_ROOT / "bin" / "noether-verify"
DEFAULT_MUTANT_BIN = NOETHER_ROOT / "bin" / "noether-mutant"
DEFAULT_MEGASWARM_CLI = NOETHER_ROOT / "tools" / "noether-symbiote" / "megaswarm" / "cli.mjs"
DEFAULT_CERT_PATH = (
    NOETHER_ROOT / "discoveries" / "vade_v7" / "out" / "algebra" / "quartic_auto.cert.json"
)


def _parse_json_stdout(raw: str) -> dict[str, Any]:
    text = raw.strip()
    if not text:
        return {}
    try:
        return json.loads(text)
    except json.JSONDecodeError:
        idx = text.find("{")
        if idx >= 0:
            return json.loads(text[idx:])
        raise


def verify_noether_cert(
    cert_path: str | Path,
    *,
    verify_bin: str | Path = DEFAULT_VERIFY_BIN,
    timeout_sec: float = 15.0,
) -> dict[str, Any]:
    """Verify a Noether JSON certificate via the frozen `noether-verify` TCB binary."""
    vbin = Path(verify_bin)
    if not vbin.exists():
        raise FileNotFoundError(f"noether-verify binary not found: {vbin}")
    proc = subprocess.run(
        [str(vbin), "--cert", str(cert_path), "--json"],
        capture_output=True,
        text=True,
        timeout=timeout_sec,
    )
    data = _parse_json_stdout(proc.stdout)
    if not data:
        return {
            "valid": False,
            "error": (proc.stderr or proc.stdout or f"exit {proc.returncode}").strip(),
        }
    return data


def admit_to_mutant(
    cert_path: str | Path,
    mutant_root: str | Path,
    *,
    mutant_bin: str | Path = DEFAULT_MUTANT_BIN,
    timeout_sec: float = 20.0,
) -> dict[str, Any]:
    """Initialize a Mutant Super-Linux root, admit a cert, and audit the SHA-256 chain."""
    mbin = Path(mutant_bin)
    if not mbin.exists():
        raise FileNotFoundError(f"noether-mutant binary not found: {mbin}")
    mroot = Path(mutant_root)
    mroot.mkdir(parents=True, exist_ok=True)

    subprocess.run(
        [str(mbin), "init", "--root", str(mroot), "--json"],
        capture_output=True,
        text=True,
        check=True,
        timeout=timeout_sec,
    )
    admit_proc = subprocess.run(
        [str(mbin), "admit", "--root", str(mroot), "--cert", str(cert_path), "--json"],
        capture_output=True,
        text=True,
        timeout=timeout_sec,
    )
    receipt = _parse_json_stdout(admit_proc.stdout)

    audit_proc = subprocess.run(
        [str(mbin), "audit", "--root", str(mroot), "--json"],
        capture_output=True,
        text=True,
        timeout=timeout_sec,
    )
    audit = _parse_json_stdout(audit_proc.stdout)

    status = str(receipt.get("status", ""))
    return {
        "admitted": admit_proc.returncode == 0 and status == "VERIFIED",
        "quarantined": status == "QUARANTINED",
        "audit_valid": audit_proc.returncode == 0 and bool(audit.get("valid")),
        "receipt": receipt,
        "audit": audit,
    }


def dispatch_to_megaswarm(
    root_dir: str | Path,
    *,
    n: int = 4,
    tasks: int = 4,
    monitor_mode: str = "combined",
    cli_path: str | Path = DEFAULT_MEGASWARM_CLI,
    timeout_sec: float = 60.0,
) -> dict[str, Any]:
    """Dispatch tasks to Noether's N×N V8 + Super-Linux Mega Swarm CLI."""
    cpath = Path(cli_path)
    if not cpath.exists():
        raise FileNotFoundError(f"megaswarm CLI not found: {cpath}")
    rdir = Path(root_dir)
    rdir.mkdir(parents=True, exist_ok=True)
    proc = subprocess.run(
        [
            "node",
            str(cpath),
            "--n",
            str(n),
            "--tasks",
            str(tasks),
            "--monitor-mode",
            monitor_mode,
            "--root",
            str(rdir),
        ],
        cwd=str(NOETHER_ROOT),
        capture_output=True,
        text=True,
        timeout=timeout_sec,
    )
    report = _parse_json_stdout(proc.stdout)
    if not report:
        raise RuntimeError(
            f"megaswarm CLI failed (exit {proc.returncode}): {proc.stderr or proc.stdout}"
        )
    return report


def run_noether_compounding_cycle(
    workdir: str | Path,
    *,
    generations: int = 3,
    cert_path: str | Path = DEFAULT_CERT_PATH,
    run_megaswarm: bool = True,
) -> dict[str, Any]:
    """Run abstra-strat compounding loop + Noether TCB verify + Mutant admit + Mega Swarm."""
    wdir = Path(workdir)
    wdir.mkdir(parents=True, exist_ok=True)
    lib_path = wdir / "library.json"
    hist_path = wdir / "history.jsonl"

    records = run_evolution_loop(
        generations=generations,
        library_path=lib_path,
        history_path=hist_path,
        reset_library=True,
    )
    library = PrimitiveLibrary.load(lib_path)
    last = records[-1]

    tcb = verify_noether_cert(cert_path)
    mutant = admit_to_mutant(cert_path, wdir / "mutant")

    swarm_report: dict[str, Any] | None = None
    megaswarm_healthy = True
    if run_megaswarm:
        swarm_report = dispatch_to_megaswarm(
            wdir / "swarm", n=4, tasks=4, monitor_mode="combined"
        )
        megaswarm_healthy = bool(
            swarm_report.get("monitorReport", {}).get("allHealthy")
            and swarm_report.get("masterChainValid")
            and swarm_report.get("masterAudit", {}).get("valid")
        )

    summary_payload = {
        "library_version_hash": library.version_hash(),
        "library_size": len(library.primitives),
        "held_out_score": last.held_out_score,
        "train_score": last.train_score,
        "avg_ast_size": last.avg_ast_size,
        "reused_abstractions": list(last.reused_abstractions),
        "noether_tcb_valid": bool(tcb.get("valid")),
        "mutant_admitted": bool(mutant.get("admitted")),
        "mutant_audit_valid": bool(mutant.get("audit_valid")),
        "megaswarm_ran": run_megaswarm,
        "megaswarm_healthy": megaswarm_healthy,
    }
    digest = hashlib.sha256(
        json.dumps(summary_payload, sort_keys=True).encode("utf-8")
    ).hexdigest()
    receipt = {
        **summary_payload,
        "receipt_sha256": digest,
        "tcb_report": tcb,
        "mutant_audit": mutant.get("audit"),
        "megaswarm_summary": (
            {
                "n": swarm_report.get("n"),
                "monitorCount": swarm_report.get("monitorCount"),
                "tasksSucceeded": swarm_report.get("tasksSucceeded"),
                "tasksRejected": swarm_report.get("tasksRejected"),
                "allHealthy": swarm_report.get("monitorReport", {}).get("allHealthy"),
                "masterChainValid": swarm_report.get("masterChainValid"),
            }
            if swarm_report is not None
            else None
        ),
    }

    receipt_path = wdir / "noether_bridge_receipt.json"
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    receipt["receipt_path"] = str(receipt_path)
    return receipt
