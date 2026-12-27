# First Steps in Verifying the seL4 Core Platform

* **Authors:** Mathieu Paturel, Isitha Subasinghe, Gernot Heiser
* **Year and venue:** 2023, Asia-Pacific Workshop on Systems
* **Link:** [doi:10.1145/3609510.3609821](https://doi.org/10.1145/3609510.3609821)
* **Found by:** [P3 seL4 proofs search](../reports/2026-12-27-p3-automated-review.md)
* **Read:** abstract, and the project’s status page through a tool’s answers to questions
* **Relevant to:** sandbox and proofs

## Summary

Specifies the library of the Core Platform, now called Microkit, and proves that it does what the specification says. It also checks a mapping from a system’s description to capDL.

## Assumptions and threat model

The proofs use a simplified model of seL4 that suits automatic solvers.

## Evidence

Automatic proofs with SMT solvers.

## Limitations

The [status page](https://trustworthy.systems/projects/microkit/verification) lists the link from the simplified model to seL4’s own specification as still to be done, and verified initialisation as in progress.

## Relevance to agentic-seL4

* **A possible method for our tool servers**, whose main loop is similar: wait, handle, reply.
* It gives nothing for permissions that change. A Microkit system is fixed when it is built.
