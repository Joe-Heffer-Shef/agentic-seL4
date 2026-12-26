# Trident: A Tri-LLM Architecture for Securing Dynamic Agentic AI Systems

* **Authors:** Vishnu Asutosh Dasu, Lilit Avetisyan, Jorge Guajardo, Gang Tan
* **Year and venue:** 2026, arXiv preprint
* **Link:** [arXiv:2611.35150](https://arxiv.org/abs/2611.35150)
* **Found by:** [P1 automated review](../reports/2026-12-22-p1-automated-review.md)
* **Read:** tool summary only (an automated extraction from the full text, and a tool’s answers to questions about the paper)
* **Relevant to:** both

## Summary

Splits an agent into planner, data and policy models, with a deterministic monitor that lets a task’s policy change only within limits fixed in advance.

## Assumptions and threat model

Untrusted data tries to cause actions or gain permissions. The user, the root policy and the tools’ metadata are trusted, and every call is assumed to pass through the monitor.

## Evidence

Lean 4 proofs about an abstract monitor: executed calls stay within the root policy, and an attacker can cause at most 2^(β+σ) observable traces, where β and σ are budgets in bits.

## Limitations

The authors say that the guarantee is for integrity and not confidentiality. The implementation is not verified as a whole.

## Relevance to agentic-seL4

Its limit on policy changes resembles the monitor’s refusal of some supervisor requests. As with DP-Bits, the bound is on influence and not on leaks.
