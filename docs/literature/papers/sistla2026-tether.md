# Tether: Verified Stateful Policy Engine for System-Level Monitoring of Agents

* **Authors:** Meghana Aparna Sistla, Alaia Solko-Breslin, Somesh Jha, Aditya Kanade, Krishnamurthy Dj Dvijotham
* **Year and venue:** 2026, arXiv preprint
* **Link:** [arXiv:2611.25599](https://arxiv.org/abs/2611.25599)
* **Found by:** [P1 automated review](../reports/2026-12-22-p1-automated-review.md)
* **Read:** tool summary only (an automated extraction from the full text, and a tool’s answers to questions about the paper)
* **Relevant to:** both

## Summary

Runs each shell command in a copy-on-write layer, turns its system calls into abstract actions, and commits the effects only if a policy engine written in Lean allows them.

## Assumptions and threat model

The agent may run any command and knows the policy. The host kernel, the tracer, the overlay driver, the network proxy and the step from system calls to actions are trusted. Sandbox escapes are out of scope.

## Evidence

Lean 4 proofs of four properties of the policy language and seven safety invariants of one policy. Replaying recorded runs, it blocked all 344 attacks in scope, with 4.7% false positives.

## Limitations

The step from system calls to actions is tested and not proved. Noninterference is not covered.

## Relevance to agentic-seL4

The nearest match to our monitor’s invariants (`THM-01` to `THM-07`), for a policy engine on Linux. It trusts the operating system that seL4 would replace.
