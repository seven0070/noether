# Controlled improvement gate

A candidate model may replace the baseline only when all of the following hold.

1. The baseline score of the unfine-tuned model is already recorded in [`baseline/BASELINE.md`](baseline/BASELINE.md). The comparison score is the held-out suite.
2. The candidate is evaluated on the same tasks, the same checker, and the same conditions.
3. The candidate's checked pass count is higher than the baseline.
4. No candidate output is treated as a proof unless `bin/noether verify-ai` accepts it.
5. The protected verifier and the status lattice stay unchanged.

A self-diagnostic note from the model is a proposal. It becomes an improvement only after the checked score rises.

No improved model has been released.
