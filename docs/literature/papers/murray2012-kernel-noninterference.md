# Noninterference for Operating System Kernels

* **Authors:** Toby Murray, Daniel Matichuk, Matthew Brassil, Peter Gammie, Gerwin Klein
* **Year and venue:** 2012, Certified Programs and Proofs
* **Link:** [doi:10.1007/978-3-642-35308-6_12](https://doi.org/10.1007/978-3-642-35308-6_12)
* **Found by:** [P5 refinement search](../reports/2026-12-27-p5-automated-review.md)
* **Read:** abstract, and the full text through a tool’s answers to questions
* **Relevant to:** proofs

## Summary

Defines the information flow properties used for [the proof about seL4](murray2013-sel4-information-flow.md), so that refinement preserves them. Which domain an event belongs to can depend on the state.

## Assumptions and threat model

Every event can happen in every state, and every kernel call ends.

## Evidence

Isabelle/HOL. Theorem 2 says that if the behaviours of C are a subset of those of A, both properties carry over from A to C. This works because the conditions proved about A rule out any open choice whose result a domain can see.

## Limitations

The seL4 proof was unfinished when this was written. The properties do not cover what a run that never ends reveals.

## Relevance to agentic-seL4

* **It is the simplest answer to our question:** remove visible choices from the model, and ordinary refinement is enough. Our model has none, because every step is a function.
* **“Every event can happen” is our `works` and `fits`.** The seL4 proof assumes it for the kernel. For us it is a hypothesis about each run, which [can fail because of a secret](../reports/2026-12-27-p5-automated-review.md#what-thm-11-should-add).
