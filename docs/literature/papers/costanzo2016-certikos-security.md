# End-to-End Verification of Information-Flow Security for C and Assembly Programs

* **Authors:** David Costanzo, Zhong Shao, Ronghui Gu
* **Year and venue:** 2016, Programming Language Design and Implementation (PLDI)
* **Link:** [doi:10.1145/2908080.2908100](https://doi.org/10.1145/2908080.2908100)
* **Found by:** [P5 refinement search](../reports/2026-12-27-p5-automated-review.md)
* **Read:** abstract, and the full text through a tool’s answers to questions
* **Relevant to:** proofs

## Summary

Proves that processes of the mCertiKOS kernel learn nothing about each other, from a specification down to assembly code. What a user may see is given by an observation function, which can also describe deliberate release.

## Assumptions and threat model

User programs are arbitrary, but communication between processes is switched off. The hardware model is trusted.

## Evidence

Coq. A simulation has to map states that look the same to an observer to states that look the same. Theorem 1 then carries security to the machine, if the machine is deterministic.

## Limitations

No release is proved for the kernel itself, only isolation. The model leaves out instructions such as reading the cycle counter.

## Relevance to agentic-seL4

* **Our `rel_` assumptions do the same job as its condition on what looks the same**, but only for what a tool has received, for taints and for capabilities. What a domain sees has no such assumption.
* **Finding leaks by proof:** process numbers given out in order leaked, and had to be changed. Our limits need the same check.
