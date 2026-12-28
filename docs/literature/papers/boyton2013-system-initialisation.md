# Formally Verified System Initialisation

* **Authors:** Andrew Boyton, June Andronick, Callum Bannister, Matthew Fernandez, Xin Gao, David Greenaway, Gerwin Klein, Corey Lewis, Thomas Sewell
* **Year and venue:** 2013, Formal Engineering Methods
* **Link:** [doi:10.1007/978-3-642-41202-8_6](https://doi.org/10.1007/978-3-642-41202-8_6)
* **Found by:** [P3 seL4 proofs search](../reports/2026-12-27-p3-automated-review.md)
* **Read:** abstract, and the full text through a tool’s answers to questions. We also read the current theorem and its conditions in l4v at our pinned commit
* **Relevant to:** sandbox and proofs

## Summary

Proves that an algorithm for starting a seL4 system reaches the state that a capDL specification describes. It also relates a capDL state to the policy of [the integrity theorem](sewell2011-sel4-integrity.md).

## Assumptions and threat model

The kernel starts correctly and reports its memory correctly. Only the initialiser runs. The specification is well-formed.

## Evidence

Isabelle/HOL. If the initialiser finishes, every object is as the specification says or belongs to the initialiser.

## Limitations

It does not show that the initialiser succeeds. The C loader is a separate program with no proof. The initialiser keeps the capabilities that it copied. In the current sources the specification may not contain capabilities to devices, free memory or address space pools, and l4v runs the proof for 32-bit Arm only.

## Relevance to agentic-seL4

* **It does not cover our start-up.** The [capDL loader](../../spec/sandbox.md#starting-from-a-capdl-specification) that we use is the C program, on AArch64 and x86-64. The agent image also has devices.
* **It is still the right target.** A specification that is well-formed in this sense could be proved to meet a policy.
* **What the loader keeps matters**, because the integrity theorem counts capabilities that nobody can reach. See #46.
