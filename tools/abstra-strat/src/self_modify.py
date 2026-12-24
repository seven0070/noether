"""Sandboxed Darwin Gödel Machine (DGM)-style self-modification gate.

STRICT INVARIANTS:
  - ONLY `src/proposer.py` and `src/abstractor.py` may be patched.
  - Any attempt to modify `src/evaluator.py`, `tasks/*`, or `tests/*` raises `ImmutableTargetError`.
  - SHA-256 digests of immutable files are verified both before AND after every patch.
  - Every candidate patch is evaluated via the immutable benchmark suite in an isolated subprocess;
    if tests fail or benchmark score drops, the file is atomically rolled back.
"""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Callable

REPO_ROOT = Path(__file__).resolve().parent.parent

MUTABLE_TARGETS = frozenset({"src/proposer.py", "src/abstractor.py"})
IMMUTABLE_FILES = (
    "src/evaluator.py",
    "src/noether_bridge.py",
    "tasks/dataset.json",
    "tasks/dsl.py",
    "tasks/strategic_game.py",
)


class ImmutableTargetError(PermissionError):
    """Raised when self-modification attempts to alter an immutable target."""


@dataclass
class SelfModifyResult:
    """Audit record returned for every DGM-style self-modification proposal."""

    target: str
    accepted: bool
    rolled_back: bool
    baseline_score: float
    candidate_score: float
    reason: str
    immutable_hashes_ok: bool


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def snapshot_immutable_hashes(repo_root: Path = REPO_ROOT) -> dict[str, str]:
    return {
        rel: _sha256_file(repo_root / rel)
        for rel in IMMUTABLE_FILES
        if (repo_root / rel).exists()
    }


def _default_benchmark_fn(repo_root: Path) -> tuple[bool, float, str]:
    """Run a 1-generation smoke benchmark inside a fresh subprocess."""
    code = (
        "import json, tempfile\n"
        "from pathlib import Path\n"
        "from src.loop import run_evolution_loop\n"
        "with tempfile.TemporaryDirectory() as td:\n"
        "    recs = run_evolution_loop(generations=2, library_path=Path(td)/'lib.json', history_path=Path(td)/'h.jsonl')\n"
        "    last = recs[-1]\n"
        "    score = round(0.5 * last.train_score + 0.5 * last.held_out_score, 6)\n"
        "    print(json.dumps({'ok': True, 'score': score}))\n"
    )
    try:
        proc = subprocess.run(
            [sys.executable, "-c", code],
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            timeout=30,
        )
    except subprocess.TimeoutExpired:
        return False, 0.0, "benchmark timed out"
    if proc.returncode != 0:
        return False, 0.0, (proc.stderr or proc.stdout or f"exit {proc.returncode}").strip()
    try:
        data = json.loads(proc.stdout.strip().splitlines()[-1])
        return bool(data.get("ok")), float(data.get("score", 0.0)), ""
    except Exception as exc:  # noqa: BLE001
        return False, 0.0, f"invalid benchmark output: {exc}"


def _normalize_target(target_rel: str, repo_root: Path) -> str:
    candidate = (repo_root / target_rel).resolve()
    try:
        rel = candidate.relative_to(repo_root.resolve()).as_posix()
    except ValueError as exc:
        raise ImmutableTargetError(f"target escapes repository root: {target_rel!r}") from exc
    if rel not in MUTABLE_TARGETS:
        raise ImmutableTargetError(
            f"target {rel!r} is IMMUTABLE (allowed: {sorted(MUTABLE_TARGETS)})"
        )
    return rel


def apply_self_modification(
    target_rel: str,
    new_source: str,
    *,
    repo_root: Path = REPO_ROOT,
    benchmark_fn: Callable[[Path], tuple[bool, float, str]] | None = None,
) -> SelfModifyResult:
    """Safely propose a patch to `src/proposer.py` or `src/abstractor.py` with auto-rollback."""
    rel = _normalize_target(target_rel, repo_root)
    target_path = repo_root / rel
    if not target_path.exists():
        raise FileNotFoundError(f"target does not exist: {target_path}")

    bench = benchmark_fn or _default_benchmark_fn
    before_hashes = snapshot_immutable_hashes(repo_root)
    backup = target_path.read_text(encoding="utf-8")

    base_ok, base_score, base_err = bench(repo_root)
    if not base_ok:
        return SelfModifyResult(
            target=rel,
            accepted=False,
            rolled_back=False,
            baseline_score=base_score,
            candidate_score=0.0,
            reason=f"baseline benchmark failed: {base_err}",
            immutable_hashes_ok=True,
        )

    # Atomic write candidate patch.
    tmp = target_path.with_suffix(target_path.suffix + ".dgm.tmp")
    tmp.write_text(new_source, encoding="utf-8")
    tmp.replace(target_path)

    cand_ok, cand_score, cand_err = bench(repo_root)
    after_hashes = snapshot_immutable_hashes(repo_root)
    hashes_ok = before_hashes == after_hashes

    if not hashes_ok:
        target_path.write_text(backup, encoding="utf-8")
        return SelfModifyResult(
            target=rel,
            accepted=False,
            rolled_back=True,
            baseline_score=base_score,
            candidate_score=cand_score,
            reason="auto-rollback: immutable file hash changed",
            immutable_hashes_ok=False,
        )

    if not cand_ok:
        target_path.write_text(backup, encoding="utf-8")
        return SelfModifyResult(
            target=rel,
            accepted=False,
            rolled_back=True,
            baseline_score=base_score,
            candidate_score=cand_score,
            reason=f"auto-rollback: benchmark failed ({cand_err})",
            immutable_hashes_ok=True,
        )

    if cand_score < base_score:
        target_path.write_text(backup, encoding="utf-8")
        return SelfModifyResult(
            target=rel,
            accepted=False,
            rolled_back=True,
            baseline_score=base_score,
            candidate_score=cand_score,
            reason=f"auto-rollback: score regressed ({base_score:.4f} -> {cand_score:.4f})",
            immutable_hashes_ok=True,
        )

    return SelfModifyResult(
        target=rel,
        accepted=True,
        rolled_back=False,
        baseline_score=base_score,
        candidate_score=cand_score,
        reason=f"accepted ({base_score:.4f} -> {cand_score:.4f})",
        immutable_hashes_ok=True,
    )
