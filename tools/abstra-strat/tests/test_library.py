"""Tests for persistent versioned PrimitiveLibrary store and held-out gating."""

from pathlib import Path

from src.library import Primitive, PrimitiveLibrary


def test_library_persistence_and_version_hash(tmp_path: Path) -> None:
    lib_path = tmp_path / "library.json"
    lib = PrimitiveLibrary(lib_path)
    ok, msg = lib.add_or_reject(
        Primitive(
            name="fn_0",
            arity=0,
            body="(map (lam (+ (* 2 $0) 1)))",
            origin_tasks=["train_affine_map"],
            lilo_label="map_affine_2x_plus_1",
        ),
        baseline_held_out=0.25,
        candidate_held_out=0.75,
        compression_gain=12,
    )
    assert ok is True
    assert msg == "accepted:fn_0"
    h1 = lib.version_hash()
    lib.save()

    reloaded = PrimitiveLibrary.load(lib_path)
    assert reloaded.version == 1
    assert reloaded.version_hash() == h1
    assert "fn_0" in reloaded.primitives
    assert reloaded.primitives["fn_0"].lilo_label == "map_affine_2x_plus_1"


def test_library_deduplicates_and_rejects_held_out_regression() -> None:
    lib = PrimitiveLibrary()
    p1 = Primitive(name="fn_0", arity=0, body="(map (lam (* $0 $0)))")
    ok, _ = lib.add_or_reject(
        p1, baseline_held_out=0.25, candidate_held_out=0.25, compression_gain=6
    )
    assert ok is True

    # Duplicate body (even with extra whitespace) must be rejected.
    dup = Primitive(name="fn_99", arity=0, body="  (map  (lam  (*  $0  $0))) ")
    ok, reason = lib.add_or_reject(
        dup, baseline_held_out=0.25, candidate_held_out=0.50, compression_gain=6
    )
    assert ok is False
    assert reason == "duplicate_body"

    # Regression on held-out score must be strictly rejected.
    bad = Primitive(name="fn_1", arity=0, body="(map (lam (+ $0 1)))")
    ok, reason = lib.add_or_reject(
        bad, baseline_held_out=0.75, candidate_held_out=0.50, compression_gain=10
    )
    assert ok is False
    assert reason == "held_out_regression"
    assert "fn_1" not in lib.primitives
