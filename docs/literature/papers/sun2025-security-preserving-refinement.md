# Generalized Security-Preserving Refinement for Concurrent Systems

* **Authors:** Huan Sun, David Sanán, Jingyi Wang, Yongwang Zhao, Jun Sun, Wenhai Wang
* **Year and venue:** 2025, ACM Conference on Computer and Communications Security
* **Link:** [doi:10.1145/3719027.3765138](https://doi.org/10.1145/3719027.3765138)
* **Found by:** [P5 refinement search](../reports/2026-12-27-p5-automated-review.md)
* **Read:** abstract, and the full text through a tool’s answers to questions. The conditions were read in the Isabelle sources
* **Relevant to:** proofs

## Summary

A method for proving that refinement keeps information flow security when several parts run at once. One example is an auction that releases its result on purpose.

## Assumptions and threat model

The policy is fixed. The scheduler does not depend on secrets. Timing is out of scope.

## Evidence

Isabelle/HOL. Six conditions on a simulation are enough. They ask that each step keeps its domain, that the policy is respected, and that states which look the same stay so. Extra steps in the implementation are allowed if the abstract state does not change.

## Limitations

No C code is verified. The specification may leave no visible choice open. The text says that the implementation’s policy is stricter, but the condition is the reverse: every flow that the abstract policy allows has to be allowed in the implementation’s policy. The [Isabelle sources](https://github.com/IS2Lab/Refine_IFS) agree with the printed condition. The printed condition on states that look the same has its subscripts swapped, so take that one from the sources too.

## Relevance to agentic-seL4

* **Useful if one step of the model becomes several in the C code.** `THM-11` has no rule for extra steps, and `outside_step` will probably need one for the kernel and the tool servers.
* It does not help with permissions that change, since its policy is fixed.
