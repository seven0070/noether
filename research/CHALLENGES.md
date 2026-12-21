# Noether Research Challenges

This page invites researchers who did not build Noether to check, extend, or replace the current candidate results. It does not record any outside participation. Level 5 remains open until such a record exists.

The finite values in [`paper/distinct_rado_x2y.md`](../paper/distinct_rado_x2y.md) are certified candidates. Novelty is unconfirmed. No priority claim is made.

## How to take part

Write to the repository owner with the challenge name, the equation, and the certificate or counterexample. Do not treat a reply, or the absence of a reply, as confirmation.

A submission should include enough information for another person to recheck it:

- the equation, the number of colors, and whether variables must be pairwise distinct;
- an explicit coloring for a lower bound, or a formula and an unsatisfiability proof for an upper bound;
- the checker command that accepts the artifact.

## Challenge 1 — Reproduction

Independently reconstruct one certified candidate.

The suggested first case is the candidate `D_3(8) = 786` for `x + 2y = 8z` with three colors and pairwise-distinct variables.

A reproduction may use any solver and any encoding. It should not rely on the Noether encoder. The stored artifacts can be rechecked with:

```bash
./scripts/outsider_recheck.sh
./scripts/check_distinct_rado.sh
```

A successful reproduction confirms the computation. It does not by itself establish novelty.

## Challenge 2 — Extension

Investigate a related equation family that this repository has not classified.

Examples:

- 3-color distinct-variable thresholds for `x + 3y = kz`;
- 2-color distinct-variable thresholds for `x + 2y = kz` at an odd `k` not already tabulated by Towell;
- the open 2-color conjecture registered in [`LEVEL4.md`](LEVEL4.md).

The participant owns the mathematical question and the decision to publish.

## Challenge 3 — Original research

Bring a mathematical problem of the participant's own choosing and use Noether only as a search or checking tool.

The participant owns the question, the research decisions, and the resulting manuscript. With the participant's permission, the repository may record that the work used Noether. Without that permission, no adoption claim is made.

## What this page does not do

It does not contact researchers. A draft note for the repository owner is in [`OUTREACH.md`](OUTREACH.md). It does not offer a prize, a deadline, or a claim that any candidate value is new.
