# Qwen scientific agent for Noether

This directory is the laboratory interface for `Qwen/Qwen3.5-0.8B`. The model proposes. Noether checks. A proposal that the checker has not accepted is not a result.

The first measurement is a baseline of the unfine-tuned model. Fine-tuning comes after that baseline, and only if a later checked score improves.

## Trust rule

- The model may read [`NOETHER_BRIEF.md`](NOETHER_BRIEF.md) and may call `bin/noether verify-ai`.
- The model may not assign `PROVED`, `BOUNDED`, or any other status.
- A finite check stays `BOUNDED`.
- Model weights are not stored in this repository.
- Levels 3, 4, and 5 remain open.

## Phases

| Phase | Deliverable | Current state |
| --- | --- | --- |
| 1 | Coding baseline with documentation and tools | Measured before any fine-tune |
| 2 | Investigator that proposes, checks, and revises | Gated by the same checker; no discovery claimed |
| 3 | Knowledge store of checked records and failed approaches | Failed baseline approaches are stored; unverified text is not a theorem |
| 4 | Diagnostic report of capability gaps | The baseline failure list is the first diagnostic record |
| 5 | Controlled improvement | A new model is releasable only after a higher checked score |

## Run the fixture gate

```bash
./scripts/qwen_baseline.sh
```

This checks the reference programs and confirms that the broken repair program is rejected. It does not load the model.

## Run the model baseline

```bash
QWEN_PYTHON=/path/to/python-with-transformers ./scripts/qwen_baseline.sh --model
```

The runner uses non-thinking mode and greedy decoding. Conditions are `bare` (task only), `docs` (brief plus task), and `tools` (brief, task, and up to two checker repairs).

The recorded baseline is [`baseline/BASELINE.md`](baseline/BASELINE.md). On the held-out suite, the unfine-tuned model passed 0/5 bare, 3/5 with the brief, and 3/5 with checker repairs.
