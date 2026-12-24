"""Persistent versioned primitive library store for learned abstractions."""

from __future__ import annotations

import hashlib
import json
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Callable, Mapping, Sequence

from tasks.dsl import expand_primitives, parse, unparse


@dataclass
class Primitive:
    """One accepted reusable abstraction learned from winning solution traces."""

    name: str
    arity: int
    body: str
    origin_tasks: list[str] = field(default_factory=list)
    score_delta: float = 0.0
    version: int = 1
    compression_gain: int = 0
    lilo_label: str = ""

    def canonical_body(self) -> str:
        return unparse(parse(self.body))


def _canonicalize_body(body: str) -> str:
    try:
        return unparse(parse(body))
    except Exception:  # noqa: BLE001
        return " ".join(body.split())


class PrimitiveLibrary:
    """Versioned JSON-backed store of reusable abstractions with held-out gating."""

    def __init__(self, path: str | Path | None = None) -> None:
        self.path = Path(path) if path is not None else None
        self.version: int = 0
        self.primitives: dict[str, Primitive] = {}
        self.rejected: list[dict[str, object]] = []

    def body_map(self) -> dict[str, str]:
        return {name: prim.body for name, prim in self.primitives.items()}

    def has_body(self, body: str) -> bool:
        canon = _canonicalize_body(body)
        return any(_canonicalize_body(p.body) == canon for p in self.primitives.values())

    def next_name(self) -> str:
        idx = 0
        while f"fn_{idx}" in self.primitives:
            idx += 1
        return f"fn_{idx}"

    def version_hash(self) -> str:
        payload = json.dumps(
            {
                "version": self.version,
                "primitives": [
                    {"name": k, "arity": v.arity, "body": _canonicalize_body(v.body)}
                    for k, v in sorted(self.primitives.items())
                ],
            },
            sort_keys=True,
        ).encode("utf-8")
        return hashlib.sha256(payload).hexdigest()

    def expand_program(self, program: str) -> str:
        return unparse(expand_primitives(program, self.body_map()))

    def add_or_reject(
        self,
        primitive: Primitive,
        *,
        baseline_held_out: float,
        candidate_held_out: float,
        compression_gain: int = 0,
    ) -> tuple[bool, str]:
        """Accept a primitive only if non-duplicate and held-out score does not regress.

        If held-out score matches, require strictly positive compression gain.
        """
        if self.has_body(primitive.body):
            self.rejected.append({"name": primitive.name, "reason": "duplicate_body"})
            return False, "duplicate_body"

        delta = round(candidate_held_out - baseline_held_out, 6)
        if delta < 0:
            self.rejected.append(
                {
                    "name": primitive.name,
                    "reason": f"held_out_regression ({baseline_held_out:.4f} -> {candidate_held_out:.4f})",
                }
            )
            return False, "held_out_regression"

        if delta == 0 and compression_gain <= 0:
            self.rejected.append(
                {"name": primitive.name, "reason": "no_score_or_compression_gain"}
            )
            return False, "no_score_or_compression_gain"

        stored_name = primitive.name if primitive.name not in self.primitives else self.next_name()
        self.version += 1
        self.primitives[stored_name] = Primitive(
            name=stored_name,
            arity=primitive.arity,
            body=_canonicalize_body(primitive.body),
            origin_tasks=list(primitive.origin_tasks),
            score_delta=delta,
            version=self.version,
            compression_gain=compression_gain,
            lilo_label=primitive.lilo_label,
        )
        return True, f"accepted:{stored_name}"

    def commit_if_beneficial(
        self,
        candidates: Sequence[Primitive],
        *,
        baseline_held_out: float,
        score_fn: Callable[[Mapping[str, str]], float],
        compression_gains: Mapping[str, int] | None = None,
    ) -> tuple[list[Primitive], list[tuple[str, str]]]:
        """Evaluate each candidate abstraction against held-out score before committing."""
        accepted: list[Primitive] = []
        rejected: list[tuple[str, str]] = []
        gains = compression_gains or {}
        current_score = baseline_held_out

        for cand in candidates:
            trial_map = self.body_map()
            trial_name = cand.name if cand.name not in trial_map else self.next_name()
            trial_map[trial_name] = cand.body
            cand_score = score_fn(trial_map)
            ok, reason = self.add_or_reject(
                Primitive(
                    name=trial_name,
                    arity=cand.arity,
                    body=cand.body,
                    origin_tasks=list(cand.origin_tasks),
                    compression_gain=int(gains.get(cand.name, cand.compression_gain)),
                    lilo_label=cand.lilo_label,
                ),
                baseline_held_out=current_score,
                candidate_held_out=cand_score,
                compression_gain=int(gains.get(cand.name, cand.compression_gain)),
            )
            if ok:
                accepted.append(self.primitives[trial_name])
                current_score = cand_score
            else:
                rejected.append((cand.name, reason))
        return accepted, rejected

    def save(self, path: str | Path | None = None) -> Path:
        target = Path(path) if path is not None else self.path
        if target is None:
            raise ValueError("no path configured for PrimitiveLibrary.save()")
        target.parent.mkdir(parents=True, exist_ok=True)
        payload = {
            "version": self.version,
            "version_hash": self.version_hash(),
            "primitives": [asdict(p) for p in self.primitives.values()],
            "rejected": self.rejected,
        }
        tmp = target.with_suffix(target.suffix + ".tmp")
        tmp.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        tmp.replace(target)
        return target

    @classmethod
    def load(cls, path: str | Path) -> "PrimitiveLibrary":
        target = Path(path)
        lib = cls(path=target)
        if not target.exists():
            return lib
        data = json.loads(target.read_text(encoding="utf-8"))
        lib.version = int(data.get("version", 0))
        for item in data.get("primitives", []):
            prim = Primitive(
                name=item["name"],
                arity=int(item.get("arity", 0)),
                body=item["body"],
                origin_tasks=list(item.get("origin_tasks", [])),
                score_delta=float(item.get("score_delta", 0.0)),
                version=int(item.get("version", lib.version)),
                compression_gain=int(item.get("compression_gain", 0)),
                lilo_label=item.get("lilo_label", ""),
            )
            lib.primitives[prim.name] = prim
        lib.rejected = list(data.get("rejected", []))
        return lib
