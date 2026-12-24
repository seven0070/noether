"""IMMUTABLE sandboxed evaluator combining deterministic verification and adversarial lookahead.

IMPORTANT: `src/self_modify.py` and generated candidates MUST NEVER modify this file
or held-out task fixtures under `tasks/`.
All candidate evaluations execute in an isolated subprocess (`python -I`) with stripped
environment variables, temporary cwd, CPU/memory resource limits, and wall-clock timeouts.
"""

from __future__ import annotations

import json
import os
import resource
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Mapping, Sequence

from tasks.dsl import ast_size, used_primitives
from tasks.strategic_game import evaluate_strategic_weights

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_DATASET_PATH = REPO_ROOT / "tasks" / "dataset.json"

# Embedded isolated runner script executed inside `python -I` subprocess.
_SANDBOX_RUNNER = r"""
import json
import resource
import sys

def _apply_limits(mem_bytes: int, cpu_sec: int) -> None:
    try:
        resource.setrlimit(resource.RLIMIT_CPU, (cpu_sec, cpu_sec))
    except Exception:
        pass
    try:
        resource.setrlimit(resource.RLIMIT_AS, (mem_bytes, mem_bytes))
    except Exception:
        pass

def main() -> None:
    payload = json.loads(sys.stdin.read())
    _apply_limits(int(payload["mem_bytes"]), int(payload["cpu_sec"]))
    sys.path.insert(0, payload["repo_root"])
    from tasks.dsl import verify_task_cases, ast_size, used_primitives
    mode = payload.get("mode", "cases")
    if mode == "python_snippet":
        # Safe timeout/limit smoke check for arbitrary candidate snippets.
        ns = {"__builtins__": {"range": range, "len": len, "sum": sum, "int": int, "list": list}}
        exec(payload["code"], ns, ns)
        print(json.dumps({"ok": True, "result": ns.get("result")}))
        return
    expr = payload["expr"]
    cases = payload["cases"]
    lib = payload["library"]
    ok, passed, total, errors = verify_task_cases(expr, cases, library=lib)
    out = {
        "ok": ok,
        "passed": passed,
        "total": total,
        "errors": errors,
        "ast_size": ast_size(expr),
        "used_primitives": sorted(used_primitives(expr)),
    }
    print(json.dumps(out))

if __name__ == "__main__":
    main()
"""


@dataclass
class EvalResult:
    """Structured result returned by the immutable sandboxed evaluator."""

    task_id: str
    expr: str
    ok: bool
    score: float
    passed: int
    total: int
    ast_size: int
    used_primitives: list[str] = field(default_factory=list)
    errors: list[str] = field(default_factory=list)
    timed_out: bool = False


def load_dataset(path: str | Path = DEFAULT_DATASET_PATH) -> dict[str, Any]:
    return json.loads(Path(path).read_text(encoding="utf-8"))


def _run_sandbox(
    payload: Mapping[str, Any],
    *,
    timeout_sec: float = 2.5,
    mem_mb: int = 512,
    cpu_sec: int = 3,
) -> tuple[bool, dict[str, Any] | None, str, bool]:
    """Execute payload inside an isolated `python -I` subprocess locked to a temp dir."""
    full_payload = dict(payload)
    full_payload["repo_root"] = str(REPO_ROOT)
    full_payload["mem_bytes"] = int(mem_mb * 1024 * 1024)
    full_payload["cpu_sec"] = int(cpu_sec)

    with tempfile.TemporaryDirectory(prefix="abstra-sandbox-") as tmpdir:
        clean_env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "HOME": tmpdir}
        try:
            proc = subprocess.run(
                [sys.executable, "-I", "-c", _SANDBOX_RUNNER],
                input=json.dumps(full_payload),
                text=True,
                capture_output=True,
                cwd=tmpdir,
                env=clean_env,
                timeout=timeout_sec,
            )
        except subprocess.TimeoutExpired:
            return False, None, f"sandbox timeout after {timeout_sec}s", True

        if proc.returncode != 0:
            err = (proc.stderr or proc.stdout or f"exit {proc.returncode}").strip()
            return False, None, err, False

        try:
            return True, json.loads(proc.stdout.strip()), "", False
        except json.JSONDecodeError as exc:
            return False, None, f"invalid sandbox output: {exc}", False


def evaluate_candidate(
    task_id: str,
    expr: str,
    cases: Sequence[Mapping[str, Any]],
    *,
    library: Mapping[str, str] | None = None,
    timeout_sec: float = 2.5,
    mem_mb: int = 512,
) -> EvalResult:
    """Evaluate one DSL candidate expression inside the isolated sandbox."""
    ok, data, err, timed_out = _run_sandbox(
        {
            "mode": "cases",
            "expr": expr,
            "cases": list(cases),
            "library": dict(library or {}),
        },
        timeout_sec=timeout_sec,
        mem_mb=mem_mb,
    )
    if not ok or data is None:
        return EvalResult(
            task_id=task_id,
            expr=expr,
            ok=False,
            score=0.0,
            passed=0,
            total=len(cases),
            ast_size=ast_size(expr) if expr.strip().startswith("(") else 999,
            used_primitives=[],
            errors=[err],
            timed_out=timed_out,
        )

    passed = int(data["passed"])
    total = max(1, int(data["total"]))
    size = int(data["ast_size"])
    # Correctness dominates (0.0..1.0); compact expressions earn a small bonus tie-breaker.
    accuracy = passed / total
    compact_bonus = 0.05 * (1.0 / (1.0 + size / 10.0)) if data["ok"] else 0.0
    return EvalResult(
        task_id=task_id,
        expr=expr,
        ok=bool(data["ok"]),
        score=round(accuracy + compact_bonus, 6),
        passed=passed,
        total=int(data["total"]),
        ast_size=size,
        used_primitives=list(data.get("used_primitives", [])),
        errors=list(data.get("errors", [])),
        timed_out=False,
    )


def evaluate_python_snippet(code: str, *, timeout_sec: float = 1.0, mem_mb: int = 512) -> tuple[bool, Any, str, bool]:
    """Run a small Python snippet inside the sandbox (used to verify timeout/memory guards)."""
    ok, data, err, timed_out = _run_sandbox(
        {"mode": "python_snippet", "code": code},
        timeout_sec=timeout_sec,
        mem_mb=mem_mb,
        cpu_sec=max(1, int(timeout_sec) + 1),
    )
    if not ok or data is None:
        return False, None, err, timed_out
    return True, data.get("result"), "", False


def evaluate_split(
    solutions: Mapping[str, str],
    tasks: Sequence[Mapping[str, Any]],
    *,
    library: Mapping[str, str] | None = None,
    timeout_sec: float = 2.5,
) -> dict[str, Any]:
    """Score a dictionary of {task_id: expr} across an entire train or held-out split."""
    results: dict[str, EvalResult] = {}
    solved = 0
    total_ast = 0
    reused: set[str] = set()
    for task in tasks:
        tid = task["id"]
        expr = solutions.get(tid, "")
        if not expr:
            res = EvalResult(
                task_id=tid,
                expr="",
                ok=False,
                score=0.0,
                passed=0,
                total=len(task["cases"]),
                ast_size=0,
                errors=["no candidate proposed"],
            )
        else:
            res = evaluate_candidate(tid, expr, task["cases"], library=library, timeout_sec=timeout_sec)
        results[tid] = res
        if res.ok:
            solved += 1
            total_ast += res.ast_size
            reused.update(res.used_primitives)

    n = max(1, len(tasks))
    accuracy = solved / n
    avg_ast = round(total_ast / max(1, solved), 3) if solved else 0.0
    return {
        "accuracy": round(accuracy, 4),
        "solved": solved,
        "total": len(tasks),
        "avg_ast_size": avg_ast,
        "reused_primitives": sorted(reused),
        "results": results,
    }


def evaluate_strategic_policy(
    weights: Mapping[str, float],
    *,
    backend: str = "auto",
) -> dict[str, Any]:
    """Delegate strategic adversarial scoring to OpenSpiel adapter or Nim minimax."""
    return evaluate_strategic_weights(weights, backend=backend)
