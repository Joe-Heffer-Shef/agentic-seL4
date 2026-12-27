# On Refinement-Closed Security Properties and Nondeterministic Compositions

* **Authors:** Toby Murray, Gavin Lowe
* **Year and venue:** 2009, Electronic Notes in Theoretical Computer Science
* **Link:** [doi:10.1016/j.entcs.2009.08.017](https://doi.org/10.1016/j.entcs.2009.08.017)
* **Found by:** [P8 co-author search](../reports/2026-12-27-p8-co-authors.md)
* **Read:** abstract
* **Relevant to:** proofs

## Summary

Looks at systems made of critical components surrounded by components that are as hostile as possible. A security property that must hold for every refinement can then fail for a false reason: it compares two runs in which a hostile component behaves in ways that no single implementation could.

## Assumptions and threat model

Not known beyond the abstract.

## Evidence

The abstract describes a weaker form of such properties, which ignores these inconsistent pairs, and a way to test for it with existing automatic tools.

## Limitations

Only the abstract has been read.

## Relevance to agentic-seL4

* **The same problem arises for untrusted tool servers.** Search P7 recommends that a program, the same in both runs, decides what a server does. That rules out inconsistent pairs, so we should not need the weaker property.
* **Read it if the server steps are modelled with open choices instead.** It belongs with search P5 (#33).
