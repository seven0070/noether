"""Tests for evolutionary proposer and library reuse."""

from src.evaluator import load_dataset
from src.library import Primitive, PrimitiveLibrary
from src.proposer import LocalEvolutionaryProposer, format_library_prompt, select_proposer
from tasks.dsl import used_primitives


def test_local_proposer_reuses_learned_primitives() -> None:
    ds = load_dataset()
    holdout = ds["held_out"]
    proposer = LocalEvolutionaryProposer(max_ast_budget=9)

    empty_lib = PrimitiveLibrary()
    b1 = proposer.propose(holdout, empty_lib, generation=1)
    assert b1.backend == "local_evolutionary"

    lib = PrimitiveLibrary()
    lib.add_or_reject(
        Primitive(name="fn_0", arity=0, body="(map (lam (+ (* 2 $0) 1)))", lilo_label="map_affine_2x_plus_1"),
        baseline_held_out=0.25,
        candidate_held_out=0.75,
        compression_gain=12,
    )
    lib.add_or_reject(
        Primitive(name="fn_1", arity=0, body="(map (lam (* $0 $0)))", lilo_label="map_square"),
        baseline_held_out=0.75,
        candidate_held_out=1.0,
        compression_gain=10,
    )
    b2 = proposer.propose(holdout, lib, generation=2)
    comp_expr = b2.candidates["holdout_sq_affine_sum"][0]
    assert used_primitives(comp_expr) == {"fn_0", "fn_1"}
    assert "map_affine_2x_plus_1" in format_library_prompt(lib)


def test_auto_proposer_selects_local_without_keys(monkeypatch) -> None:
    monkeypatch.delenv("OPENAI_API_KEY", raising=False)
    p = select_proposer("auto")
    assert isinstance(p, LocalEvolutionaryProposer)
