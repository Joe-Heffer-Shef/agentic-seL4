# DP-Bits: Bounding the Influence of Untrusted Data on AI Agent Planners with Priced Guidance

* **Authors:** Nils Lukas, Tameem Bakr
* **Year and venue:** 2026, arXiv preprint
* **Link:** [arXiv:2612.05556](https://arxiv.org/abs/2612.05556)
* **Found by:** [P1 automated review](../reports/2026-12-22-p1-automated-review.md)
* **Read:** tool summary only (an automated extraction from the full text, and a tool’s answers to questions about the paper)
* **Relevant to:** sandbox

## Summary

The planner never reads untrusted documents. It asks multiple-choice questions of a reader without tools, and each answer is charged to a budget of bits for its source.

## Assumptions and threat model

The attacker controls some sources and may adapt. Labels on sources and the size of budgets are trusted.

## Evidence

Proved by hand: with a budget of B bits, untrusted data makes any outcome at most 2^B times as likely as it would be with that data muted.

## Limitations

Values passed to a tool unread are not bounded, and the successful attacks used them. Large budgets give a loose bound.

## Relevance to agentic-seL4

A precedent for giving the sanitiser a limit in bits ([open decision 3](../../proposals/red-teaming.md#decisions)). The direction differs: this bounds influence on the planner, and ours would bound what leaks out, so the theorem does not carry over.
