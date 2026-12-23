# Maturity ladder

This note records where Noether stands against a five-level research goal. A level is marked achieved only when the evidence for that level exists. Planned work is not counted as completion.

## Level 1 — Working scientific language

**Status: demonstrated.**

Noether executes mathematical and physical programs and attaches a status from the kernel lattice: `PROVED`, `CERTIFIED`, `BOUNDED`, `CHECKED`, `REFUTED`, or `UNKNOWN`. The language, bytecode VM, and examples are in this repository. See [`README.md`](../README.md) and [`examples/`](../examples/).

## Level 2 — Proof-producing discovery system

**Status: demonstrated for certified search, with an independent recheck of one pair.**

The discovery campaign emits SAT models and UNSAT DRAT proofs that `bin/noether-verify` checks. [`discoveries/VALIDATION.md`](../discoveries/VALIDATION.md) records a separate recheck of the distinct-variable pair for `x + 2y = z`: the value is 58. [`scripts/discovery_cycle.sh`](../scripts/discovery_cycle.sh) repeats that search from a lower bound and keeps a lesson only after the model or DRAT proof checks. [`discoveries/autonomous/RESULTS.md`](../discoveries/autonomous/RESULTS.md) records a repeated family search whose lessons were kept only after the same checks. [`scripts/recheck_external_proofs.sh`](../scripts/recheck_external_proofs.sh) asks `drat-trim` and `cake_lpr` to accept the stored UNSAT proofs. Those checkers did not produce the proofs.

This level does not require the result to be new. It requires the certificate to be checkable without trusting the search.

## Level 3 — Original mathematical breakthrough

**Status: not achieved.**

Level 3 needs a previously unsolved problem, a novelty check, and confirmation by independent mathematicians. The repeated campaign certified further 3-color distinct values for `x + 2y = kz`, including 58, 85, 88, 183, and 786. For `k = 4` the campaign rechecked the published valuation coloring, and the distinct-variable threshold is infinite because the ordinary 3-color threshold is published as infinite. The same published lemma also makes the distinct-variable threshold infinite for `k = 12, 20, 28, 32, 36`, after the same local recheck. Lemma 3.1 of the same paper makes the ordinary 3-color threshold infinite for every integer `k ≥ 9`, and the distinct-variable threshold is infinite for the same reason. The research loop rechecked that coloring for `k = 9` through `24`. [`discoveries/autonomous/LITERATURE.md`](../discoveries/autonomous/LITERATURE.md) records a per-candidate literature check dated 2026-12-21. OEIS A083074 and Khamseh and Safareh, arXiv:2611.01714, give the ordinary 3-color value 43 for `x + 2y = z`, with repeated variables allowed. That ordinary value is a lower comparison for the distinct-variable candidate 58. The checked sources give ordinary lower bounds and published infinite cases; they do not give the finite 3-color distinct-variable values. That search was not exhaustive. A screen of the 2026 research-paper index, in [`PAPER_INDEX_SCREEN.md`](PAPER_INDEX_SCREEN.md), found no featured paper that states those finite distinct values or supplies the missing Level 3 confirmation. The same screen left the ordinary 3-color value of `x + 2y = 8z` unpublished in the checked tables. A local certified computation gives that ordinary value as 422, which is a lower comparison for the distinct-variable candidate 786. `drat-trim` and `cake_lpr` accepted the stored UNSAT proofs. [`paper/distinct_rado_x2y.md`](../paper/distinct_rado_x2y.md) is a manuscript draft of those candidate values. [`discoveries/autonomous/STRUCTURE.md`](../discoveries/autonomous/STRUCTURE.md) records an interval coloring of `{1..785}` and a checked family of at least `2^184` avoiding colorings. [`scripts/check_distinct_rado.sh`](../scripts/check_distinct_rado.sh) rebuilds the stored formulas from the equation and rechecks those colorings. No independent mathematician has confirmed novelty. Until that confirmation exists, Noether has not reached Level 3.

## Level 4 — Autonomous scientific discovery

**Status: not achieved.**

Level 4 needs agents that formulate conjectures, learn from counterexamples, and establish previously unknown results with little human intervention. The campaign in [`discoveries/autonomous/RESULTS.md`](../discoveries/autonomous/RESULTS.md) proposes a monotonicity conjecture, tests the next equation, and withdraws the conjecture after the checked value 24 contradicts the checked value 58. [`scripts/research_loop.sh`](../scripts/research_loop.sh) repeats that rule for later coefficients: it discards a proposal when the checker rejects it, and it keeps an infinite case only after the published coloring check accepts. That loop is discovery infrastructure. It has not established a previously unknown theorem, so Level 4 is not achieved. [`research/LEVEL4.md`](../research/LEVEL4.md) registers two problems and the evaluation criteria before any autonomy experiment. The history log records that the experiment has not started. [`agents/qwen/README.md`](../agents/qwen/README.md) attaches an unfine-tuned `Qwen/Qwen3.5-0.8B` coding baseline to the checker. A model proposal is kept only when `bin/noether verify-ai` accepts it. That baseline is not a previously unknown theorem, so Level 4 remains open.

Harness² ([google-research/harness2](https://github.com/google-research/harness2)) refines an agent harness by Propose–Probe–Compose without a ground-truth verifier. Noether can borrow the loop and must keep the opposite rule: the probe is the trusted checker, and a lesson is retained only when that checker accepts the model or the proof. Harness edits, model text, and solver output cannot upgrade a status.

[karpathy/autoresearch](https://github.com/karpathy/autoresearch) keeps a change only when a fixed evaluation metric improves, and discards it otherwise. AlphaEvolve ([arXiv:2506.13131](https://arxiv.org/abs/2506.13131)) keeps a candidate only after an automated evaluator scores it. Noether uses that keep-or-discard rule for mathematical proposals. The evaluator is the trusted checker. Noether does not edit programs, and a proposal that the checker has not accepted is not a result.

## Level 5 — Independent scientific adoption

**Status: not achieved.**

Level 5 needs researchers who did not build Noether to use it for discoveries of their own. [`docs/OUTSIDER.md`](OUTSIDER.md) explains how such a researcher can recheck the certificates with [`scripts/outsider_recheck.sh`](../scripts/outsider_recheck.sh) and run another equation. [`research/CHALLENGES.md`](../research/CHALLENGES.md) invites reproduction, extension, and original research. No outside discovery is recorded here. The outreach note in [`research/OUTREACH.md`](../research/OUTREACH.md) has not been sent.

## Finish line

The finish line used here is the one in the project discussion: a repeatable, independently checked discovery of a previously unknown mathematical result, later used by researchers outside the project. Levels 1 and 2 are the current evidence. The later campaign adds certified candidate values, a withdrawn conjecture, a literature dossier, and a one-command recheck path. Levels 3, 4, and 5 remain open.

## What would count as the next evidence

1. A candidate result whose literature status stays unconfirmed until an independent check is recorded. The current dossier is [`discoveries/autonomous/LITERATURE.md`](../discoveries/autonomous/LITERATURE.md).
2. Certificates that a checker outside the original solve accepts. The stored certificates can be rechecked with [`scripts/outsider_recheck.sh`](../scripts/outsider_recheck.sh).
3. A second run that reaches the same checked conclusion.
4. Confirmation by mathematicians who did not produce the certificates.
5. A later discovery made with Noether by someone outside this project.
