# Assume but Verify: Deductive Verification of Leaked Information in Concurrent Applications

* **Authors:** Toby Murray, Mukesh Tiwari, Gidon Ernst, David A. Naumann
* **Year and venue:** 2023, ACM Conference on Computer and Communications Security
* **Link:** [doi:10.1145/3576915.3623141](https://doi.org/10.1145/3576915.3623141)
* **Found by:** [P8 co-author search](../reports/2026-12-27-p8-co-authors.md)
* **Read:** abstract
* **Relevant to:** proofs

## Summary

Splits a proof about a program that releases data on purpose. One part shows that it releases only what its annotations declare. The other checks those annotations against a policy.

## Assumptions and threat model

Not known beyond the abstract.

## Evidence

An extension of the program logic SecCSL, with a verifier that was applied to several case studies.

## Limitations

Only the abstract has been read. The verifier is separate from Isabelle, so a result would not connect to our theorems by itself.

## Relevance to agentic-seL4

A model for the sanitiser’s contract: prove that the code releases only what the filter accepts, and review the filter separately. `THM-08` already draws that line for the abstract model.
