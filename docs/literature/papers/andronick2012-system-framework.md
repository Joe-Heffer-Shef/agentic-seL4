# Formal System Verification - Extension 2

* **Authors:** June Andronick, Gerwin Klein
* **Year and venue:** 2012, technical report (NICTA, for AOARD)
* **Link:** [doi:10.21236/ADA570949](https://doi.org/10.21236/ADA570949)
* **Found by:** [P8 co-author search](../reports/2026-12-27-p8-co-authors.md)
* **Read:** abstract, and the full text through a tool’s answers to questions
* **Relevant to:** proofs

## Summary

A framework for proving a property of a whole system on a verified kernel, when only a few of its components are trusted.

## Assumptions and threat model

The kernel’s correctness and integrity are inputs. Nothing is assumed about what untrusted components do. The property may not depend on anything that they can write.

## Evidence

Isabelle/HOL. The main theorem says that the kernel’s steps and the users’ steps together keep an invariant. Kernel calls by untrusted components are covered by the kernel’s integrity property, and their own steps need no proof. Trusted components need a proof each.

## Limitations

Covers invariants of one run, and not confidentiality, which the report calls ongoing work. Shared memory between components is left to future work. The obligations for trusted components stay strong, and the framework had not been tried on a real system.

## Relevance to agentic-seL4

* **Supports the structure recommended in [search P7](../reports/2026-12-27-p7-automated-review.md)**: no proof for untrusted parts, and one proof for each trusted server.
* **Shows how to split `outside_step`** into kernel calls by trusted domains, kernel calls by untrusted ones, and steps outside the kernel.
* **Does not fill our gap**, since we need confidentiality and share buffers.
