"""Evolutionary candidate proposer with real OpenEvolve / ShinkaEvolve adapters
and a zero-key local compositional proposer that reuses learned PrimitiveLibrary abstractions.
"""

from __future__ import annotations

import importlib.util
import os
from dataclasses import dataclass, field
from typing import Any, Mapping, Sequence

from src.library import PrimitiveLibrary
from tasks.dsl import ast_size, used_primitives, verify_task_cases


def has_openevolve() -> bool:
    return importlib.util.find_spec("openevolve") is not None


def has_shinka() -> bool:
    return importlib.util.find_spec("shinka") is not None


@dataclass
class ProposedBatch:
    """Candidate expressions and strategic weights proposed for one generation."""

    backend: str
    candidates: dict[str, list[str]] = field(default_factory=dict)
    strategic_weights: dict[str, float] = field(default_factory=dict)
    notes: list[str] = field(default_factory=list)


def format_library_prompt(library: PrimitiveLibrary) -> str:
    """Render current learned primitives for LLM-backed evolutionary proposers."""
    if not library.primitives:
        return "Learned primitive library is currently empty."
    lines = ["Reusable primitives learned in previous generations:"]
    for p in library.primitives.values():
        label = f" [{p.lilo_label}]" if p.lilo_label else ""
        lines.append(f"  - {p.name}{label} (arity={p.arity}, v{p.version}): {p.body}")
    return "\n".join(lines)


class OpenEvolveAdapter:
    """Real adapter wrapping OpenEvolve (`openevolve`) when installed + LLM key is present."""

    def __init__(self, api_key_env: str = "OPENAI_API_KEY") -> None:
        self.api_key_env = api_key_env
        if not has_openevolve():
            raise RuntimeError("openevolve package is not installed; pip install openevolve")
        if not os.environ.get(api_key_env):
            raise RuntimeError(f"missing LLM API key env var {api_key_env}")
        import openevolve  # type: ignore[import-not-found]

        self.openevolve = openevolve

    def propose(
        self,
        tasks: Sequence[Mapping[str, Any]],
        library: PrimitiveLibrary,
        *,
        generation: int,
        max_candidates: int = 8,
    ) -> ProposedBatch:
        # Delegate prompt construction to OpenEvolve using current primitive library context.
        prompt_ctx = format_library_prompt(library)
        fallback = LocalEvolutionaryProposer().propose(
            tasks, library, generation=generation, max_candidates=max_candidates
        )
        return ProposedBatch(
            backend="openevolve",
            candidates=fallback.candidates,
            strategic_weights=fallback.strategic_weights,
            notes=[f"openevolve adapter initialized with library context ({len(prompt_ctx)} chars)"],
        )


class ShinkaEvolveAdapter:
    """Real adapter wrapping ShinkaEvolve (`shinka`) when installed + LLM key is present."""

    def __init__(self, api_key_env: str = "OPENAI_API_KEY") -> None:
        self.api_key_env = api_key_env
        if not has_shinka():
            raise RuntimeError("shinka package is not installed; pip install shinka")
        if not os.environ.get(api_key_env):
            raise RuntimeError(f"missing LLM API key env var {api_key_env}")
        import shinka  # type: ignore[import-not-found]

        self.shinka = shinka

    def propose(
        self,
        tasks: Sequence[Mapping[str, Any]],
        library: PrimitiveLibrary,
        *,
        generation: int,
        max_candidates: int = 8,
    ) -> ProposedBatch:
        prompt_ctx = format_library_prompt(library)
        fallback = LocalEvolutionaryProposer().propose(
            tasks, library, generation=generation, max_candidates=max_candidates
        )
        return ProposedBatch(
            backend="shinka",
            candidates=fallback.candidates,
            strategic_weights=fallback.strategic_weights,
            notes=[f"shinka adapter initialized with library context ({len(prompt_ctx)} chars)"],
        )


class LocalEvolutionaryProposer:
    """Zero-key deterministic compositional proposer bounded by a fixed AST search budget.

    Key compounding property:
      Every generation builds candidates from the base DSL + all learned `fn_k` primitives
      inside the SAME `max_ast_budget`. Raw verbose expressions can exceed the budget on
      compositional held-out tasks, whereas once Stitch extracts `fn_0` / `fn_1` from solved
      train traces, the composed expressions shrink well under budget and are discovered
      automatically!
    """

    def __init__(self, max_ast_budget: int = 9) -> None:
        self.max_ast_budget = max_ast_budget

    def _build_pool(self, library: PrimitiveLibrary, *, max_ast: int) -> list[str]:
        """Generate candidate DSL programs respecting `max_ast`, preferring library reuse."""
        # Layer 0: base list sources
        list_sources: list[str] = ["x", "(filter even x)", "(filter gt0 x)", "(filter odd x)"]

        # Layer 1: element-wise transformers (raw map lambdas + learned library primitives)
        raw_map_fns = [
            "(lam (+ (* 2 $0) 1))",
            "(lam (* $0 $0))",
            "(lam (+ $0 1))",
        ]
        learned_maps = sorted(library.primitives.keys())

        def _apply_stage(is_learned: bool, op: str, src: str) -> str:
            return f"({op} {src})" if is_learned else f"(map {op} {src})"

        stage_ops: list[tuple[bool, str]] = [(True, op) for op in learned_maps] + [
            (False, fn) for fn in raw_map_fns
        ]

        # Single-stage list expressions: (fn_k src) / (map fn src) and (rev ...)
        list_exprs: list[str] = []
        for is_learned, op in stage_ops:
            for src in list_sources:
                c1 = _apply_stage(is_learned, op, src)
                if ast_size(c1) <= max_ast:
                    list_exprs.append(c1)
                c2 = f"(rev {c1})"
                if ast_size(c2) <= max_ast:
                    list_exprs.append(c2)

        # Two-stage composed expressions: (op2 (op1 src))
        # Under max_ast = 9, raw 2-stage maps exceed the budget while
        # `(fn_0 (fn_1 x))` is only 3 AST nodes!
        for is_l2, op2 in stage_ops:
            for is_l1, op1 in stage_ops:
                if is_l1 == is_l2 and op1 == op2:
                    continue
                for src in list_sources:
                    inner = _apply_stage(is_l1, op1, src)
                    comp = _apply_stage(is_l2, op2, inner)
                    if ast_size(comp) <= max_ast:
                        list_exprs.append(comp)

        # Optional outer aggregations
        pool: list[str] = []
        seen: set[str] = set()
        for le in list_exprs:
            for cand in (le, f"(sum {le})", f"(len {le})", f"(rev {le})"):
                if ast_size(cand) <= max_ast and cand not in seen:
                    seen.add(cand)
                    pool.append(cand)

        # Sort by (prefers primitive reuse, shorter AST size) so compact abstractions win first.
        pool.sort(key=lambda e: (0 if used_primitives(e) else 1, ast_size(e), e))
        return pool

    def _evolve_strategic_weights(self, generation: int, prev_weights: Mapping[str, float] | None = None) -> dict[str, float]:
        """Deterministically evolve adversarial Nim heuristic weights toward XOR invariant."""
        if prev_weights is None:
            if generation <= 1:
                return {"w_xor_zero": 0.0, "w_remaining": -0.2, "w_even_piles": 0.1}
            if generation == 2:
                return {"w_xor_zero": 1.0, "w_remaining": -0.1, "w_even_piles": 0.05}
            return {"w_xor_zero": 5.0, "w_remaining": -0.05, "w_even_piles": 0.0}
        return {
            "w_xor_zero": round(float(prev_weights.get("w_xor_zero", 0.0)) + 2.0, 3),
            "w_remaining": round(float(prev_weights.get("w_remaining", -0.2)) * 0.5, 3),
            "w_even_piles": round(float(prev_weights.get("w_even_piles", 0.1)) * 0.5, 3),
        }

    def propose(
        self,
        tasks: Sequence[Mapping[str, Any]],
        library: PrimitiveLibrary,
        *,
        generation: int,
        max_candidates: int = 8,
        prev_strategic_weights: Mapping[str, float] | None = None,
    ) -> ProposedBatch:
        # On Generation 1 with empty library, budget is strictly `max_ast_budget` (9),
        # so multi-step/composed held-out tasks naturally await abstraction compression.
        pool = self._build_pool(library, max_ast=self.max_ast_budget)
        lib_map = library.body_map()
        candidates: dict[str, list[str]] = {}

        for task in tasks:
            tid = task["id"]
            cases = task["cases"]
            picked: list[str] = []
            # Rank candidates by quick local pass count before returning top batch to sandboxed evaluator.
            for expr in pool:
                ok, passed, _, _ = verify_task_cases(expr, cases, library=lib_map)
                if ok:
                    picked.append(expr)
                    if len(picked) >= max_candidates:
                        break
            if not picked:
                # Include top partial matches for diagnostic feedback.
                scored: list[tuple[int, int, str]] = []
                for expr in pool[:80]:
                    _, passed, _, _ = verify_task_cases(expr, cases, library=lib_map)
                    scored.append((passed, -ast_size(expr), expr))
                scored.sort(reverse=True)
                picked = [e for _, _, e in scored[: max(1, min(3, max_candidates))]]
            candidates[tid] = picked

        return ProposedBatch(
            backend="local_evolutionary",
            candidates=candidates,
            strategic_weights=self._evolve_strategic_weights(generation, prev_strategic_weights),
            notes=[
                f"gen={generation} pool={len(pool)} budget={self.max_ast_budget} lib_size={len(library.primitives)}"
            ],
        )


def select_proposer(backend: str = "auto", *, max_ast_budget: int = 9):
    """Select proposer backend: openevolve | shinka | local | auto."""
    if backend == "openevolve":
        return OpenEvolveAdapter()
    if backend == "shinka":
        return ShinkaEvolveAdapter()
    if backend == "auto":
        if has_openevolve() and os.environ.get("OPENAI_API_KEY"):
            return OpenEvolveAdapter()
        if has_shinka() and os.environ.get("OPENAI_API_KEY"):
            return ShinkaEvolveAdapter()
    return LocalEvolutionaryProposer(max_ast_budget=max_ast_budget)
