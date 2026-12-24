"""Tests for DGM-style self-modification gate: immutability and atomic auto-rollback."""

from pathlib import Path

import pytest

from src.self_modify import ImmutableTargetError, apply_self_modification


def _make_fake_repo(tmp_path: Path) -> Path:
    (tmp_path / "src").mkdir(parents=True)
    (tmp_path / "tasks").mkdir(parents=True)
    (tmp_path / "src" / "proposer.py").write_text("# original proposer\nVALUE = 1\n", encoding="utf-8")
    (tmp_path / "src" / "evaluator.py").write_text("# immutable evaluator\n", encoding="utf-8")
    (tmp_path / "tasks" / "dataset.json").write_text("{}\n", encoding="utf-8")
    return tmp_path


def test_blocks_immutable_targets(tmp_path: Path) -> None:
    repo = _make_fake_repo(tmp_path)
    with pytest.raises(ImmutableTargetError):
        apply_self_modification("src/evaluator.py", "# tampered\n", repo_root=repo)
    with pytest.raises(ImmutableTargetError):
        apply_self_modification("tasks/dataset.json", '{"tampered": true}\n', repo_root=repo)
    with pytest.raises(ImmutableTargetError):
        apply_self_modification("tests/test_evaluator.py", "# tampered\n", repo_root=repo)


def test_auto_rollback_on_score_regression(tmp_path: Path) -> None:
    repo = _make_fake_repo(tmp_path)
    calls = {"n": 0}

    def fake_bench(_root: Path) -> tuple[bool, float, str]:
        calls["n"] += 1
        return (True, 0.90, "") if calls["n"] == 1 else (True, 0.50, "")

    res = apply_self_modification(
        "src/proposer.py",
        "# degraded proposer\nVALUE = -1\n",
        repo_root=repo,
        benchmark_fn=fake_bench,
    )
    assert res.accepted is False
    assert res.rolled_back is True
    assert res.immutable_hashes_ok is True
    assert "VALUE = 1" in (repo / "src" / "proposer.py").read_text(encoding="utf-8")


def test_accepts_non_regressing_patch(tmp_path: Path) -> None:
    repo = _make_fake_repo(tmp_path)
    calls = {"n": 0}

    def fake_bench(_root: Path) -> tuple[bool, float, str]:
        calls["n"] += 1
        return (True, 0.80, "") if calls["n"] == 1 else (True, 0.95, "")

    res = apply_self_modification(
        "src/proposer.py",
        "# improved proposer\nVALUE = 2\n",
        repo_root=repo,
        benchmark_fn=fake_bench,
    )
    assert res.accepted is True
    assert res.rolled_back is False
    assert res.immutable_hashes_ok is True
    assert "VALUE = 2" in (repo / "src" / "proposer.py").read_text(encoding="utf-8")
