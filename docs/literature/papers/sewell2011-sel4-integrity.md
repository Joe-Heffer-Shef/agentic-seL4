# seL4 Enforces Integrity

* **Authors:** Thomas Sewell, Simon Winwood, Peter Gammie, Toby Murray, June Andronick, Gerwin Klein
* **Year and venue:** 2011, Interactive Theorem Proving
* **Link:** [doi:10.1007/978-3-642-22863-6_24](https://doi.org/10.1007/978-3-642-22863-6_24)
* **Found by:** [P3 seL4 proofs search](../reports/2026-12-27-p3-automated-review.md)
* **Read:** abstract, and the full text through a tool’s answers to questions. We also read the current theorem statements and definitions in l4v at our pinned commit
* **Relevant to:** proofs

## Summary

Proves that a kernel call changes only what a policy lets the calling subject change (integrity), and that authority stays within the policy (authority confinement). The policy is a graph of which subject has which authority over which other.

## Assumptions and threat model

The policy covers the current state and is well-formed for the calling subject. Trusted subjects, which hold more authority, are outside the theorem.

## Evidence

Isabelle/HOL, about the kernel’s abstract specification, and carried to the C code. Both theorems are about one kernel call and hold for any policy that meets the conditions. Capabilities may change within the policy.

## Limitations

A trusted subject can reconfigure the system. A new policy then applies to later calls, and no theorem covers the change itself. Subjects connected by `grant` have to share a label.

## Relevance to agentic-seL4

* **It fits permissions that change between calls**, because the policy can be chosen again after each monitor request. The paper’s example has a trusted router manager that does the same.
* **Our system does not meet its conditions yet.** The monitor holds `grant` on tool endpoints, and start-up leaves capabilities behind. See the [search report](../reports/2026-12-27-p3-automated-review.md#what-the-sandbox-has-to-change) and #46.
* It says nothing about the monitor’s own calls, which need a separate argument.
