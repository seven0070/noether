"""Tests for immutable sandboxed evaluator: correctness, timeouts, and adversarial Nim lookahead."""

from src.evaluator import (
    evaluate_candidate,
    evaluate_python_snippet,
    evaluate_strategic_policy,
    load_dataset,
)


def test_evaluator_scores_correct_and_incorrect_candidates() -> None:
    ds = load_dataset()
    task = ds["train"][0]  # train_affine_map
    good = evaluate_candidate(task["id"], task["reference"], task["cases"])
    assert good.ok is True
    assert good.passed == len(task["cases"])
    assert good.score > 1.0

    bad = evaluate_candidate(task["id"], "(map (lam (+ $0 1)) x)", task["cases"])
    assert bad.ok is False
    assert bad.passed < len(task["cases"])
    assert len(bad.errors) >= 1


def test_evaluator_enforces_sandbox_timeout() -> None:
    ok, _, err, timed_out = evaluate_python_snippet("while True:\n    pass\n", timeout_sec=0.4)
    assert ok is False
    assert timed_out is True
    assert "timeout" in err.lower()


def test_adversarial_strategic_scoring_rewards_xor_invariant() -> None:
    weak = evaluate_strategic_policy({"w_xor_zero": 0.0, "w_remaining": -0.2, "w_even_piles": 0.1})
    strong = evaluate_strategic_policy({"w_xor_zero": 5.0, "w_remaining": -0.05, "w_even_piles": 0.0})
    assert float(strong["adversarial_score"]) >= float(weak["adversarial_score"])
    assert float(strong["adversarial_score"]) > 0.5
