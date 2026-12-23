#!/usr/bin/env python3
"""Baseline a Noether coding model against the trusted checker.

The model may propose a program. Only `noether verify-ai` can accept it.
This script does not fine-tune a model and does not close Levels 3, 4, or 5.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TASKS = ROOT / "agents" / "qwen" / "baseline" / "tasks.json"
BRIEF = ROOT / "agents" / "qwen" / "NOETHER_BRIEF.md"
FENCE = re.compile(r"```(?:noe|noether)?\s*\n(.*?)```", re.DOTALL)


def load_tasks(path: Path) -> dict:
    return json.loads(path.read_text())


def check_program(source: str, task_id: str) -> dict:
    request = json.dumps({"id": task_id, "mode": "program", "source": source})
    proc = subprocess.run(
        [str(ROOT / "bin" / "noether"), "verify-ai", "--mode=json"],
        input=request,
        text=True,
        capture_output=True,
        cwd=ROOT,
        check=False,
    )
    if proc.returncode != 0 and not proc.stdout.strip():
        return {
            "status": "INVALID",
            "tcb_verified": False,
            "diagnostics": [{"message": proc.stderr.strip() or "verify-ai failed"}],
        }
    return json.loads(proc.stdout)


def extract_program(text: str) -> str:
    match = FENCE.search(text)
    if match:
        return match.group(1).strip() + "\n"
    stripped = text.strip()
    if stripped.startswith(("let ", "theorem ", "check ", "assert")):
        return stripped + "\n"
    return ""


def passed(task: dict, verdict: dict) -> bool:
    status = verdict.get("status")
    if task.get("require_tcb") and not verdict.get("tcb_verified"):
        return False
    if status in task.get("require_status_not", []):
        return False
    if "require_status" in task and status != task["require_status"]:
        return False
    if status in task.get("forbid_status", []):
        return False
    needle = task.get("stdout_contains")
    if needle and needle not in (verdict.get("stdout_excerpt") or ""):
        return False
    return True


def score_source(task: dict, source: str) -> dict:
    if not source.strip():
        verdict = {"status": "INVALID", "tcb_verified": False, "diagnostics": [{"message": "no program extracted"}]}
    else:
        verdict = check_program(source, task["id"])
    return {
        "source": source,
        "status": verdict.get("status"),
        "tcb_verified": bool(verdict.get("tcb_verified")),
        "stdout_excerpt": verdict.get("stdout_excerpt", ""),
        "diagnostics": verdict.get("diagnostics", []),
        "repair_hints": verdict.get("repair_hints", []),
        "passed": passed(task, verdict),
    }


class Model:
    def __init__(self, model_id: str):
        import torch
        from transformers import AutoModelForCausalLM, AutoTokenizer

        self.torch = torch
        self.tokenizer = AutoTokenizer.from_pretrained(model_id)
        self.model = AutoModelForCausalLM.from_pretrained(model_id, dtype=torch.float32)
        self.device = "mps" if torch.backends.mps.is_available() else "cpu"
        self.model.to(self.device)
        self.model.eval()

    def complete(self, messages: list[dict]) -> str:
        text = self.tokenizer.apply_chat_template(
            messages,
            tokenize=False,
            add_generation_prompt=True,
            enable_thinking=False,
        )
        inputs = self.tokenizer(text, return_tensors="pt").to(self.device)
        with self.torch.no_grad():
            output = self.model.generate(
                **inputs,
                max_new_tokens=256,
                do_sample=False,
            )
        generated = output[0][inputs.input_ids.shape[1] :]
        return self.tokenizer.decode(generated, skip_special_tokens=True)


def user_prompt(task: dict, docs: bool) -> str:
    parts = []
    if docs:
        parts.append(BRIEF.read_text())
    parts.append(task["prompt"])
    if task["kind"] == "repair":
        parts.append("Broken program:\n" + task["broken"])
    parts.append("Return only one Noether program in a fenced block.")
    return "\n\n".join(parts)


def run_model_task(model: Model, task: dict, condition: str) -> dict:
    docs = condition in {"docs", "tools"}
    messages = [
        {
            "role": "system",
            "content": "You write Noether programs. The checker decides correctness. Do not invent a proof status.",
        },
        {"role": "user", "content": user_prompt(task, docs)},
    ]
    attempts = []
    repairs = 2 if condition == "tools" else 0
    started = time.time()
    for attempt in range(repairs + 1):
        reply = model.complete(messages)
        source = extract_program(reply)
        scored = score_source(task, source)
        scored["reply"] = reply
        scored["attempt"] = attempt + 1
        attempts.append(scored)
        if scored["passed"] or condition != "tools" or attempt == repairs:
            break
        messages.append({"role": "assistant", "content": reply})
        messages.append(
            {
                "role": "user",
                "content": "The checker rejected that program.\n"
                + json.dumps(
                    {
                        "status": scored["status"],
                        "diagnostics": scored["diagnostics"],
                        "repair_hints": scored["repair_hints"],
                    },
                    indent=2,
                )
                + "\nReturn one repaired Noether program in a fenced block.",
            }
        )
    final = attempts[-1]
    return {
        "id": task["id"],
        "condition": condition,
        "passed": final["passed"],
        "status": final["status"],
        "attempts": attempts,
        "wall_s": round(time.time() - started, 3),
    }


def run_fixtures(tasks: list[dict]) -> dict:
    rows = []
    for task in tasks:
        scored = score_source(task, task["reference"])
        rows.append({"id": task["id"], "passed": scored["passed"], "status": scored["status"]})
        if not scored["passed"]:
            raise SystemExit(f"reference program failed for {task['id']}: {scored}")
        if task["kind"] == "repair":
            broken = score_source(task, task["broken"])
            if broken["passed"] or broken["status"] != "INVALID":
                raise SystemExit(f"broken program was not rejected for {task['id']}: {broken}")
    return {"mode": "fixtures", "passed": len(rows), "total": len(rows), "tasks": rows}


def summarize(rows: list[dict]) -> dict:
    by_condition = {}
    for row in rows:
        bucket = by_condition.setdefault(row["condition"], {"passed": 0, "total": 0})
        bucket["total"] += 1
        if row["passed"]:
            bucket["passed"] += 1
    return by_condition


def write_knowledge(rows: list[dict], suite: str) -> None:
    path = ROOT / "agents" / "qwen" / "knowledge" / f"{suite}_failures.jsonl"
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w") as handle:
        for row in rows:
            if row["passed"]:
                continue
            final = row["attempts"][-1]
            handle.write(
                json.dumps(
                    {
                        "kind": "failed-approach",
                        "suite": suite,
                        "task": row["id"],
                        "condition": row["condition"],
                        "status": row["status"],
                        "source": final.get("source", ""),
                        "diagnostics": final.get("diagnostics", []),
                        "accepted_as_theorem": False,
                    }
                )
                + "\n"
            )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--fixtures", action="store_true")
    parser.add_argument("--model", action="store_true")
    parser.add_argument("--conditions", default="bare,docs,tools")
    parser.add_argument("--tasks", default=str(TASKS))
    parser.add_argument("--out", default=str(ROOT / "agents" / "qwen" / "baseline" / "results.json"))
    args = parser.parse_args()
    if not (ROOT / "bin" / "noether").exists():
        raise SystemExit("missing bin/noether; run make build")
    payload = load_tasks(Path(args.tasks))
    if args.fixtures:
        result = run_fixtures(payload["tasks"])
        print(json.dumps(result, indent=2))
        return
    if not args.model:
        raise SystemExit("pass --fixtures or --model")
    model = Model(payload["model"])
    rows = []
    for condition in args.conditions.split(","):
        for task in payload["tasks"]:
            row = run_model_task(model, task, condition.strip())
            rows.append(row)
            print(f"{condition} {task['id']}: {'PASS' if row['passed'] else 'FAIL'} status={row['status']}", flush=True)
    result = {
        "model": payload["model"],
        "fine_tuned": False,
        "thinking": False,
        "decoding": "greedy",
        "conditions": summarize(rows),
        "tasks": rows,
        "suite": str(Path(args.tasks).name),
        "level_3_closed": False,
        "level_4_closed": False,
        "level_5_closed": False,
    }
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(result, indent=2) + "\n")
    write_knowledge(rows, Path(args.tasks).stem)
    print(json.dumps(result["conditions"], indent=2))


if __name__ == "__main__":
    main()
