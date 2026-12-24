"""Creative abstraction extractor powered by Rust Stitch (`stitch_core`) with S-expression fallback.

Includes LILO-inspired descriptive auto-labeling and deduplication against an existing
PrimitiveLibrary.
"""

from __future__ import annotations

import importlib.util
from collections import Counter
from dataclasses import dataclass, field
from typing import Mapping, Sequence

from src.library import Primitive, PrimitiveLibrary
from tasks.dsl import Node, ast_size, parse, unparse


def has_stitch() -> bool:
    return importlib.util.find_spec("stitch_core") is not None


@dataclass
class CompressionOutput:
    """Result of compressing a batch of winning S-expression traces."""

    backend: str
    abstractions: list[Primitive] = field(default_factory=list)
    rewritten: list[str] = field(default_factory=list)
    raw_ast_total: int = 0
    compressed_ast_total: int = 0
    compression_ratio: float = 1.0


def infer_lilo_label(body: str) -> str:
    """Generate a concise LILO-style human-readable label for a learned lambda/primitive."""
    compact = " ".join(body.split())
    if "(* 2 $0)" in compact and "(+ (* 2 $0) 1)" in compact:
        return "map_affine_2x_plus_1" if compact.startswith("(map") else "affine_2x_plus_1"
    if "(* $0 $0)" in compact:
        return "map_square" if compact.startswith("(map") else "square"
    if compact.startswith("(map"):
        return "mapped_transform"
    if compact.startswith("(filter"):
        return "filtered_subset"
    if compact.startswith("(sum"):
        return "sum_aggregate"
    return "learned_primitive"


def _collect_subtrees(node: Node, out: list[str]) -> None:
    if isinstance(node, list):
        if len(node) >= 2 and node[0] in {"map", "filter", "lam", "+", "-", "*"}:
            out.append(unparse(node))
        for child in node:
            _collect_subtrees(child, out)


def _replace_subtree(node: Node, target_str: str, replacement: str) -> tuple[Node, int]:
    if unparse(node) == target_str:
        return replacement, 1
    if isinstance(node, list):
        replaced_count = 0
        new_children: list[Node] = []
        for child in node:
            nc, rc = _replace_subtree(child, target_str, replacement)
            new_children.append(nc)
            replaced_count += rc
        return new_children, replaced_count
    return node, 0


def fallback_compress(
    programs: Sequence[str],
    *,
    iterations: int = 2,
    origin_tasks: Sequence[str] | None = None,
    existing_library: PrimitiveLibrary | None = None,
) -> CompressionOutput:
    """Deterministic S-expression subtree-frequency compressor (zero-binary fallback)."""
    raw_total = sum(ast_size(p) for p in programs)
    rewritten = [unparse(parse(p)) for p in programs]
    origins = list(origin_tasks) if origin_tasks is not None else [f"task_{i}" for i in range(len(programs))]
    existing = existing_library or PrimitiveLibrary()
    extracted: list[Primitive] = []
    used_names = set(existing.primitives.keys())

    def _next_name() -> str:
        idx = 0
        while f"fn_{idx}" in used_names:
            idx += 1
        name = f"fn_{idx}"
        used_names.add(name)
        return name

    for _ in range(iterations):
        freq: Counter[str] = Counter()
        task_map: dict[str, list[str]] = {}
        for tid, prog in zip(origins, rewritten):
            node = parse(prog)
            subs: list[str] = []
            _collect_subtrees(node, subs)
            for s in set(subs):
                if ast_size(s) < 3:
                    continue
                if existing.has_body(s) or any(p.body == s for p in extracted):
                    continue
                freq[s] += 1
                task_map.setdefault(s, []).append(tid)

        best_body: str | None = None
        best_gain = 0
        for body, count in freq.items():
            if count < 2:
                continue
            gain = (ast_size(body) - 1) * count - ast_size(body)
            if gain > best_gain:
                best_gain = gain
                best_body = body

        if best_body is None or best_gain <= 0:
            break

        name = _next_name()
        next_rewritten: list[str] = []
        total_replacements = 0
        for prog in rewritten:
            new_node, rc = _replace_subtree(parse(prog), best_body, name)
            total_replacements += rc
            next_rewritten.append(unparse(new_node))
        rewritten = next_rewritten
        extracted.append(
            Primitive(
                name=name,
                arity=0,
                body=best_body,
                origin_tasks=sorted(set(task_map.get(best_body, []))),
                compression_gain=best_gain,
                lilo_label=infer_lilo_label(best_body),
            )
        )

    comp_total = sum(ast_size(p) for p in rewritten)
    ratio = round(raw_total / max(1, comp_total), 4)
    return CompressionOutput(
        backend="fallback_sexpr",
        abstractions=extracted,
        rewritten=rewritten,
        raw_ast_total=raw_total,
        compressed_ast_total=comp_total,
        compression_ratio=ratio,
    )


def stitch_compress(
    programs: Sequence[str],
    *,
    iterations: int = 2,
    max_arity: int = 2,
    origin_tasks: Sequence[str] | None = None,
    existing_library: PrimitiveLibrary | None = None,
) -> CompressionOutput:
    """Compress S-expression traces using the real Rust `stitch_core` library."""
    import stitch_core as sc  # type: ignore[import-not-found]

    raw_total = sum(ast_size(p) for p in programs)
    origins = list(origin_tasks) if origin_tasks is not None else [f"task_{i}" for i in range(len(programs))]
    existing = existing_library or PrimitiveLibrary()

    res = sc.compress(list(programs), iterations=iterations, max_arity=max_arity)
    extracted: list[Primitive] = []
    used_names = set(existing.primitives.keys())

    # Map Stitch's chosen names cleanly to avoid colliding with existing library names.
    name_remap: dict[str, str] = {}
    eta_stripped: set[str] = set()
    for ab in res.abstractions:
        parsed_ab = parse(ab.body)
        stripped_x = False
        if (
            isinstance(parsed_ab, list)
            and len(parsed_ab) == 3
            and parsed_ab[0] in {"map", "filter"}
            and parsed_ab[2] == "x"
        ):
            parsed_ab = parsed_ab[:2]
            stripped_x = True
        # Skip trivial wrappers like `(fn_0 x)` that add no new reusable structure.
        if (
            isinstance(parsed_ab, list)
            and len(parsed_ab) == 2
            and isinstance(parsed_ab[0], str)
            and parsed_ab[0].startswith("fn_")
            and parsed_ab[1] == "x"
        ):
            continue
        body = unparse(parsed_ab)
        if existing.has_body(body):
            continue
        target_name = ab.name
        if target_name in used_names:
            idx = 0
            while f"fn_{idx}" in used_names:
                idx += 1
            target_name = f"fn_{idx}"
        used_names.add(target_name)
        name_remap[ab.name] = target_name
        if stripped_x:
            eta_stripped.add(target_name)

        # Estimate compression gain from usage frequency across rewritten programs.
        uses = sum(1 for rw in res.rewritten if ab.name in rw)
        gain = max(1, (ast_size(body) - 1) * max(1, uses) - ast_size(body) // 2)
        matching_tasks = [
            tid for tid, rw in zip(origins, res.rewritten) if ab.name in rw
        ]
        extracted.append(
            Primitive(
                name=target_name,
                arity=int(ab.arity),
                body=body,
                origin_tasks=sorted(set(matching_tasks or origins)),
                compression_gain=gain,
                lilo_label=infer_lilo_label(body),
            )
        )

    def _remap_and_eta(node: Node) -> Node:
        if isinstance(node, str):
            mapped = name_remap.get(node, node)
            if mapped in eta_stripped:
                return [mapped, "x"]
            return mapped
        if isinstance(node, list):
            return [_remap_and_eta(ch) for ch in node]
        return node

    rewritten = [unparse(_remap_and_eta(parse(rw))) for rw in res.rewritten]

    comp_total = sum(ast_size(p) for p in rewritten)
    ratio = round(raw_total / max(1, comp_total), 4)
    return CompressionOutput(
        backend="stitch_core",
        abstractions=extracted,
        rewritten=rewritten,
        raw_ast_total=raw_total,
        compressed_ast_total=comp_total,
        compression_ratio=ratio,
    )


def compress_traces(
    programs: Sequence[str],
    *,
    backend: str = "auto",
    iterations: int = 2,
    max_arity: int = 2,
    origin_tasks: Sequence[str] | None = None,
    existing_library: PrimitiveLibrary | None = None,
) -> CompressionOutput:
    """Extract deduplicated reusable abstractions using Stitch (or clean S-expr fallback)."""
    if not programs:
        return CompressionOutput(backend="none")
    use_stitch = backend == "stitch" or (backend == "auto" and has_stitch())
    if use_stitch:
        return stitch_compress(
            programs,
            iterations=iterations,
            max_arity=max_arity,
            origin_tasks=origin_tasks,
            existing_library=existing_library,
        )
    return fallback_compress(
        programs,
        iterations=iterations,
        origin_tasks=origin_tasks,
        existing_library=existing_library,
    )
