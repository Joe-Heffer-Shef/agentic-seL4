# On Compositional Information Flow Aware Refinement

* **Authors:** Christoph Baumann, Mads Dam, Roberto Guanciale, Hamed Nemati
* **Year and venue:** 2021, IEEE Computer Security Foundations Symposium
* **Link:** [doi:10.1109/CSF51468.2021.00010](https://doi.org/10.1109/CSF51468.2021.00010)
* **Found by:** [P7 automated review](../reports/2026-12-27-p7-automated-review.md)
* **Read:** abstract
* **Relevant to:** proofs

## Summary

Asks when a more detailed system reveals no more than its abstract model allows. The abstract model serves as the statement of what may be released.

## Assumptions and threat model

Not known from the abstract.

## Evidence

The abstract describes a condition to check for each step, and an example based on oblivious RAM. It does not name a proof assistant.

## Limitations

The abstract says that refinement steps do not compose in general, and that extra conditions relating pairs of states restore this.

## Relevance to agentic-seL4

Our refinement is a simulation of a model that has no open choices, so equal behaviour in the model carries over directly. This paper matters if the C state holds secrets that the model does not have. It belongs with search P5 (#33).
