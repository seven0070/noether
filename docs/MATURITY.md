# Maturity ladder

This note records where Noether stands against a five-level research goal. A level is marked achieved only when the evidence for that level exists. Planned work is not counted as completion.

## Level 1 — Working scientific language

**Status: demonstrated.**

Noether executes mathematical and physical programs and attaches a status from the kernel lattice: `PROVED`, `CERTIFIED`, `BOUNDED`, `CHECKED`, `REFUTED`, or `UNKNOWN`. The language, bytecode VM, and examples are in this repository. See [`README.md`](../README.md) and [`examples/`](../examples/).

## Level 2 — Proof-producing discovery system

**Status: demonstrated for certified search, with an independent recheck of one pair.**

The discovery campaign emits SAT models and UNSAT DRAT proofs that `bin/noether-verify` checks. [`discoveries/VALIDATION.md`](../discoveries/VALIDATION.md) records a separate recheck of the distinct-variable pair for `x + 2y = z`: the value is 58. [`scripts/discovery_cycle.sh`](../scripts/discovery_cycle.sh) repeats that search from a lower bound and keeps a lesson only after the model or DRAT proof checks.

This level does not require the result to be new. It requires the certificate to be checkable without trusting the search.

## Level 3 — Original mathematical breakthrough

**Status: not achieved.**

Level 3 needs a previously unsolved problem, a novelty check, and confirmation by independent mathematicians. The value 58 is a certified computation. A literature search did not find that distinct-variable value, and the search was not exhaustive. No independent mathematician has confirmed novelty. Until that confirmation exists, Noether has not reached Level 3.

## Level 4 — Autonomous scientific discovery

**Status: not achieved.**

Level 4 needs agents that formulate conjectures, learn from counterexamples, and establish previously unknown results with little human intervention. The repository has a sandboxed verification bridge. It does not yet contain a run in which an autonomous agent produced a previously unknown theorem and its certificates. A deterministic search that rediscovers a stored value is Level 2 infrastructure, not Level 4.

Harness² ([google-research/harness2](https://github.com/google-research/harness2)) refines an agent harness by Propose–Probe–Compose without a ground-truth verifier. Noether can borrow the loop and must keep the opposite rule: the probe is the trusted checker, and a lesson is retained only when that checker accepts the model or the proof. Harness edits, model text, and solver output cannot upgrade a status.

## Level 5 — Independent scientific adoption

**Status: not achieved.**

Level 5 needs researchers who did not build Noether to use it for discoveries of their own. No such adoption is recorded here. Adoption cannot be completed by adding features to this repository.

## Finish line

The finish line used here is the one in the project discussion: a repeatable, independently checked discovery of a previously unknown mathematical result, later used by researchers outside the project. Levels 1 and 2 are the current evidence. Levels 3, 4, and 5 remain open.

## What would count as the next evidence

1. A candidate result whose literature status stays unconfirmed until an independent check is recorded.
2. Certificates that a checker outside the original solve accepts.
3. A second run that reaches the same checked conclusion.
4. Confirmation by mathematicians who did not produce the certificates.
5. A later discovery made with Noether by someone outside this project.
