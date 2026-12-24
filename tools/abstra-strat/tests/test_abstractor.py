"""Tests for Stitch and S-expression fallback compression with semantic equivalence."""

from src.abstractor import compress_traces, fallback_compress, has_stitch
from tasks.dsl import eval_expr

SAMPLE_TRACES = [
    "(map (lam (+ (* 2 $0) 1)) x)",
    "(sum (map (lam (+ (* 2 $0) 1)) x))",
    "(rev (map (lam (+ (* 2 $0) 1)) x))",
    "(map (lam (* $0 $0)) x)",
    "(sum (map (lam (* $0 $0)) x))",
    "(map (lam (* $0 $0)) (filter even x))",
]


def _check_semantic_preservation(res, test_input):
    lib_map = {p.name: p.body for p in res.abstractions}
    for orig, rw in zip(SAMPLE_TRACES, res.rewritten):
        assert eval_expr(rw, test_input, library=lib_map) == eval_expr(orig, test_input)


def test_fallback_compress_reduces_ast_and_preserves_semantics() -> None:
    res = fallback_compress(SAMPLE_TRACES, iterations=2)
    assert res.backend == "fallback_sexpr"
    assert len(res.abstractions) >= 2
    assert res.compressed_ast_total < res.raw_ast_total
    assert res.compression_ratio > 1.0
    _check_semantic_preservation(res, [1, 2, 3, 4])


def test_auto_compress_prefers_stitch_when_installed() -> None:
    res = compress_traces(SAMPLE_TRACES, backend="auto", iterations=2)
    if has_stitch():
        assert res.backend == "stitch_core"
    else:
        assert res.backend == "fallback_sexpr"
    assert len(res.abstractions) >= 2
    assert res.compressed_ast_total < res.raw_ast_total
    _check_semantic_preservation(res, [-2, 0, 3, 5])
