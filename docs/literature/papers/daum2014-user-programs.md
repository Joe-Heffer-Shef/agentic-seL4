# Concerned with the unprivileged: user programs in kernel refinement

* **Authors:** Matthias Daum, Nelson Billing, Gerwin Klein
* **Year and venue:** 2014, Formal Aspects of Computing
* **Link:** [doi:10.1007/s00165-014-0296-9](https://doi.org/10.1007/s00165-014-0296-9)
* **Found by:** [P8 co-author search](../reports/2026-12-27-p8-co-authors.md)
* **Read:** abstract
* **Relevant to:** proofs

## Summary

Strengthens seL4’s correctness theorem so that it says something about the programs that run on the kernel. Each program is told apart, and can reach only its own virtual memory.

## Assumptions and threat model

Not known beyond the abstract.

## Evidence

A machine-checked extension of the seL4 proofs. The authors say that it prepares the way for proving noninterference between user programs, and helps with proofs about whole systems on seL4.

## Limitations

Only the abstract has been read. We have not checked whether the extension is in the current l4v.

## Relevance to agentic-seL4

The most direct route we have found from l4v to the kernel part of `outside_step`. Find out whether it is maintained before assuming anything about the kernel by hand. It belongs with search P3 (#34).
