# Unfine-tuned Qwen3.5-0.8B baseline

Model: `Qwen/Qwen3.5-0.8B`, not fine-tuned. Decoding: non-thinking, greedy, at most 256 new tokens. Date: 2026-12-21. Device: Apple MPS with the Transformers reference kernels.

A task passes only when `bin/noether verify-ai` accepts the extracted program and the required status matches. The model does not assign the status.

## Scores

| Suite | Bare | Documentation | Documentation and checker repairs |
| --- | ---: | ---: | ---: |
| Brief-aligned tasks | 1/6 | 6/6 | 6/6 |
| Held-out tasks | 0/5 | 3/5 | 3/5 |

The brief-aligned tasks sit close to the examples in [`../NOETHER_BRIEF.md`](../NOETHER_BRIEF.md). The held-out tasks use different numbers, a different polynomial identity, and a different syntax error. The held-out score is the stricter baseline.

Machine records: [`results.json`](results.json) and [`heldout_results.json`](heldout_results.json).

## What the checker rejected

Without the brief, the model often invented a `program` keyword, wrote Python, or used `assert x = 4`.

With the brief, three held-out tasks passed: the product program, the square expansion proved by `poly`, and the finite cube check, which stayed `BOUNDED`.

Two held-out tasks failed, and two checker repairs did not change the rejected program.

- Repair task: the model kept `by poly` inside the theorem braces. The checker reported that `}` was expected before `by`.
- False product: the model wrote `assert_eq(x, 10, "product")` for `3 * 3`. The checker refuted the assertion. The task required a program whose status is `REFUTED`, such as `check 3 * 3 == 10`.

## What this baseline does not show

Documentation helped on these small tasks. Checker feedback did not repair the two held-out failures. No fine-tune has been run. No new mathematical result was produced. Levels 3, 4, and 5 remain open.

A later model may be compared with this held-out score. A higher checked score is required before that model is treated as an improvement.
