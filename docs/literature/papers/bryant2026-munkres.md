# Munkres’ General Topology Autoformalized in Isabelle/HOL

* **Authors:** Dustin Bryant, Jonathan Julián Huerta y Munive, Cezary Kaliszyk, Josef Urban
* **Year and venue:** 2026, arXiv preprint
* **Link:** [arXiv:2604.07455](https://arxiv.org/abs/2604.07455)
* **Found by:** [P8 co-author search](../reports/2026-12-27-p8-co-authors.md)
* **Read:** abstract
* **Relevant to:** proofs

## Summary

An experiment in which AI coding agents formalised a topology textbook in Isabelle/HOL.

## Assumptions and threat model

Not applicable.

## Evidence

The abstract reports over 85,000 lines in 24 active days, with all 806 results proved and no `sorry`. The agents wrote declarative proofs with gaps first, then filled them, with heavy use of Sledgehammer.

## Limitations

Textbook mathematics, not proofs about systems code. The abstract says that some human supervision is useful.

## Relevance to agentic-seL4

Compare its workflow with the `prove-theorem` skill, and its scale with the AI proving work (O10). The abstract does not say how the authors checked that each statement means what the book says, which is what our audit is for.
