"""End-to-end 3-generation compounding loop integration test."""

import json
from pathlib import Path

from src.loop import run_evolution_loop


def test_three_generation_compounding_loop(tmp_path: Path) -> None:
    lib_path = tmp_path / "library.json"
    hist_path = tmp_path / "history.jsonl"

    records = run_evolution_loop(
        generations=3,
        library_path=lib_path,
        history_path=hist_path,
        reset_library=True,
    )
    assert len(records) == 3

    lines = [json.loads(line) for line in hist_path.read_text(encoding="utf-8").splitlines() if line.strip()]
    assert len(lines) == 3

    # Held-out score must be non-decreasing across generations.
    ho_scores = [r.held_out_score for r in records]
    assert ho_scores[1] >= ho_scores[0]
    assert ho_scores[2] >= ho_scores[1]
    assert ho_scores[-1] == 1.0

    # At least one abstraction must be added in Gen 1 and reused in Gen 2+.
    assert len(records[0].new_abstractions) >= 1
    assert len(records[1].reused_abstractions) >= 1
    assert len(records[2].reused_abstractions) >= 1

    # Average AST size must strictly decrease once abstractions are reused.
    assert records[1].avg_ast_size < records[0].avg_ast_size
    assert records[0].compression_ratio > 1.0
