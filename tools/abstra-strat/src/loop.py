"""Compounding outer loop wiring proposer -> sandboxed evaluator -> Stitch abstractor -> held-out gate."""

from __future__ import annotations

import argparse
import json
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

from src.abstractor import compress_traces
from src.evaluator import (
    DEFAULT_DATASET_PATH,
    REPO_ROOT,
    evaluate_candidate,
    evaluate_split,
    evaluate_strategic_policy,
    load_dataset,
)
from src.library import PrimitiveLibrary
from src.proposer import select_proposer


@dataclass
class GenerationRecord:
    """Telemetry persisted per generation to `runs/history.jsonl`."""

    generation: int
    proposer_backend: str
    abstractor_backend: str
    strategic_backend: str
    train_score: float
    train_solved: int
    train_total: int
    held_out_score: float
    held_out_solved: int
    held_out_total: int
    avg_ast_size: float
    compression_ratio: float
    adversarial_score: float
    library_size: int
    new_abstractions: list[str] = field(default_factory=list)
    rejected_abstractions: list[str] = field(default_factory=list)
    reused_abstractions: list[str] = field(default_factory=list)
    library_version_hash: str = ""


def _pick_best_per_task(
    proposed: dict[str, list[str]],
    tasks: list[dict[str, Any]],
    library: dict[str, str],
) -> tuple[dict[str, str], dict[str, Any]]:
    chosen: dict[str, str] = {}
    eval_map: dict[str, Any] = {}
    for task in tasks:
        tid = task["id"]
        cands = proposed.get(tid, [])
        best_res = None
        for expr in cands:
            res = evaluate_candidate(tid, expr, task["cases"], library=library)
            if best_res is None or res.score > best_res.score:
                best_res = res
        if best_res is not None:
            chosen[tid] = best_res.expr
            eval_map[tid] = best_res
        else:
            chosen[tid] = ""
    return chosen, eval_map


def run_evolution_loop(
    *,
    generations: int = 3,
    dataset_path: str | Path = DEFAULT_DATASET_PATH,
    library_path: str | Path | None = None,
    history_path: str | Path | None = None,
    proposer_backend: str = "auto",
    abstractor_backend: str = "auto",
    strategic_backend: str = "auto",
    max_ast_budget: int = 9,
    reset_library: bool = False,
) -> list[GenerationRecord]:
    """Run the 6-step compounding abstraction + strategic judgment cycle."""
    runs_dir = REPO_ROOT / "runs"
    lib_file = Path(library_path) if library_path is not None else runs_dir / "library.json"
    hist_file = Path(history_path) if history_path is not None else runs_dir / "history.jsonl"
    hist_file.parent.mkdir(parents=True, exist_ok=True)
    if reset_library and lib_file.exists():
        lib_file.unlink()
    if hist_file.exists():
        hist_file.unlink()

    dataset = load_dataset(dataset_path)
    train_tasks = list(dataset["train"])
    held_out_tasks = list(dataset["held_out"])

    library = PrimitiveLibrary.load(lib_file)
    proposer = select_proposer(proposer_backend, max_ast_budget=max_ast_budget)

    records: list[GenerationRecord] = []
    prev_weights: dict[str, float] | None = None
    best_held_out = 0.0

    for gen in range(1, generations + 1):
        # 1. Load current primitive library from disk.
        library = PrimitiveLibrary.load(lib_file) if lib_file.exists() else library
        lib_map = library.body_map()

        # 2. Propose/mutate candidates using current primitives.
        train_batch = proposer.propose(
            train_tasks,
            library,
            generation=gen,
            prev_strategic_weights=prev_weights,
        )
        holdout_batch = proposer.propose(
            held_out_tasks,
            library,
            generation=gen,
            prev_strategic_weights=prev_weights,
        )
        prev_weights = dict(train_batch.strategic_weights)

        # 3. Score and prune candidates via immutable sandboxed evaluator.
        train_chosen, train_results = _pick_best_per_task(train_batch.candidates, train_tasks, lib_map)
        holdout_chosen, _ = _pick_best_per_task(holdout_batch.candidates, held_out_tasks, lib_map)

        train_eval = evaluate_split(train_chosen, train_tasks, library=lib_map)
        holdout_eval = evaluate_split(holdout_chosen, held_out_tasks, library=lib_map)
        strategic_eval = evaluate_strategic_policy(train_batch.strategic_weights, backend=strategic_backend)

        # Track primitives actually reused by winning solutions in this generation.
        reused = sorted(set(train_eval["reused_primitives"]) | set(holdout_eval["reused_primitives"]))

        # 4. Compress top winning train traces via Stitch (or S-expression fallback).
        winning_ids: list[str] = []
        winning_exprs: list[str] = []
        for task in train_tasks:
            tid = task["id"]
            res = train_results.get(tid)
            if res is not None and res.ok:
                winning_ids.append(tid)
                winning_exprs.append(res.expr)

        comp = compress_traces(
            winning_exprs,
            backend=abstractor_backend,
            iterations=2,
            max_arity=2,
            origin_tasks=winning_ids,
            existing_library=library,
        )

        # 5. Re-evaluate updated library on held-out tasks; commit ONLY if non-regressing.
        baseline_ho = max(best_held_out, float(holdout_eval["accuracy"]))

        def _score_library_on_held_out(trial_lib_map: dict[str, str]) -> float:
            trial_lib = PrimitiveLibrary()
            for pname, pbody in trial_lib_map.items():
                from src.library import Primitive
                trial_lib.primitives[pname] = Primitive(name=pname, arity=0, body=pbody)
            trial_batch = proposer.propose(held_out_tasks, trial_lib, generation=gen)
            trial_chosen, _ = _pick_best_per_task(trial_batch.candidates, held_out_tasks, trial_lib_map)
            ev = evaluate_split(trial_chosen, held_out_tasks, library=trial_lib_map)
            return float(ev["accuracy"])

        accepted, rejected = library.commit_if_beneficial(
            comp.abstractions,
            baseline_held_out=baseline_ho,
            score_fn=_score_library_on_held_out,
        )
        library.save(lib_file)

        # Compute post-commit held-out accuracy if new abstractions were accepted.
        final_ho_score = float(holdout_eval["accuracy"])
        final_ho_solved = int(holdout_eval["solved"])
        if accepted:
            post_lib_map = library.body_map()
            post_batch = proposer.propose(held_out_tasks, library, generation=gen)
            post_chosen, _ = _pick_best_per_task(post_batch.candidates, held_out_tasks, post_lib_map)
            post_eval = evaluate_split(post_chosen, held_out_tasks, library=post_lib_map)
            if float(post_eval["accuracy"]) >= final_ho_score:
                final_ho_score = float(post_eval["accuracy"])
                final_ho_solved = int(post_eval["solved"])

        best_held_out = max(best_held_out, final_ho_score)

        # 6. Persist metrics per generation to runs/history.jsonl.
        rec = GenerationRecord(
            generation=gen,
            proposer_backend=train_batch.backend,
            abstractor_backend=comp.backend,
            strategic_backend=str(strategic_eval["backend"]),
            train_score=float(train_eval["accuracy"]),
            train_solved=int(train_eval["solved"]),
            train_total=int(train_eval["total"]),
            held_out_score=float(holdout_eval["accuracy"]),
            held_out_solved=int(holdout_eval["solved"]),
            held_out_total=int(holdout_eval["total"]),
            avg_ast_size=float(train_eval["avg_ast_size"]),
            compression_ratio=float(comp.compression_ratio),
            adversarial_score=float(strategic_eval["adversarial_score"]),
            library_size=len(library.primitives),
            new_abstractions=[f"{p.name}:{p.lilo_label}" for p in accepted],
            rejected_abstractions=[f"{n}:{r}" for n, r in rejected],
            reused_abstractions=reused,
            library_version_hash=library.version_hash()[:12],
        )
        records.append(rec)
        with hist_file.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(asdict(rec)) + "\n")

    return records


def main() -> None:
    parser = argparse.ArgumentParser(description="Run abstra-strat compounding loop.")
    parser.add_argument("--generations", type=int, default=3)
    parser.add_argument("--proposer", default="auto", choices=["auto", "local", "openevolve", "shinka"])
    parser.add_argument("--abstractor", default="auto", choices=["auto", "stitch", "fallback"])
    parser.add_argument("--strategic", default="auto", choices=["auto", "openspiel", "minimax"])
    parser.add_argument("--library", default=str(REPO_ROOT / "runs" / "library.json"))
    parser.add_argument("--history", default=str(REPO_ROOT / "runs" / "history.jsonl"))
    parser.add_argument("--keep-library", action="store_true")
    args = parser.parse_args()

    records = run_evolution_loop(
        generations=args.generations,
        library_path=args.library,
        history_path=args.history,
        proposer_backend=args.proposer,
        abstractor_backend=args.abstractor,
        strategic_backend=args.strategic,
        reset_library=not args.keep_library,
    )
    for r in records:
        print(
            f"[Gen {r.generation}] train={r.train_solved}/{r.train_total} ({r.train_score:.2f}) | "
            f"held_out={r.held_out_solved}/{r.held_out_total} ({r.held_out_score:.2f}) | "
            f"avg_ast={r.avg_ast_size:.2f} | comp={r.compression_ratio:.2f}x | "
            f"adv={r.adversarial_score:.2f} | lib={r.library_size} | "
            f"new={r.new_abstractions} | reused={r.reused_abstractions}"
        )


if __name__ == "__main__":
    main()
