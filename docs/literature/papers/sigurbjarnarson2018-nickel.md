# Nickel: A Framework for Design and Verification of Information Flow Control Systems

* **Authors:** Helgi Sigurbjarnarson, Luke Nelson, Bruno Castro-Karney, James Bornholt, Emina Torlak, Xi Wang
* **Year and venue:** 2018, USENIX Symposium on Operating Systems Design and Implementation
* **Link:** [Paper](https://unsat.cs.washington.edu/papers/sigurbjarnarson-nickel.pdf)
* **Found by:** [P5 refinement search](../reports/2026-12-27-p5-automated-review.md)
* **Read:** abstract, and the full text through a tool’s answers to questions
* **Relevant to:** sandbox and proofs

## Summary

Checks the interface of a kernel for covert channels, and then its code. Two small kernels were verified, one of which tracks labels as our monitor does.

## Assumptions and threat model

One processor, with no concurrency. Timing is out of scope. The policy and the checker are trusted.

## Evidence

Proofs are found automatically with Z3. Theorem 2 carries security to the code if every step keeps the relation between the two and their outputs are equal.

## Limitations

The rule for which label may flow to which cannot change while the system runs. The interface may leave no choice open.

## Relevance to agentic-seL4

* **Its list of covert channels in interfaces is a checklist for us:** resources that run out, shared names, and error codes that say too much.
* **We checked the first for the monitor’s limits**, and found no such channel when agents neither copy capabilities nor pass them on. See the [search report](../reports/2026-12-27-p5-automated-review.md#checks-on-our-own-model).
