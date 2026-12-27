# Machine-Checked Security and Correctness Verification of the pKVM Hypervisor

* **Authors:** Xuheng Li, Elaine Li, Jason Nieh
* **Year and venue:** 2026, arXiv preprint
* **Link:** [arXiv:2612.35739](https://arxiv.org/abs/2612.35739)
* **Found by:** [P7 automated review](../reports/2026-12-27-p7-automated-review.md)
* **Read:** tool summary only (the search report). The paper could not be fetched when this was written
* **Relevant to:** proofs

## Summary

Verifies the part of Android’s hypervisor that protects virtual machines from the host.

## Assumptions and threat model

According to the search report, the host is hostile, virtual machines may collude with it, and both can make any request and give any response. Boot, firmware, hardware, the compiler and the translation tools are trusted.

## Evidence

Rocq, according to the search report. Theorem 1 says that every trace of the real system is a trace of an ideal machine. Theorem 2 says that two runs with the same host steps and the same released values look the same to the host.

## Limitations

A preprint. Neither theorem has been checked against the paper.

## Relevance to agentic-seL4

* **Theorem 2, as reported, has the shape of `THM-09`**: equal schedules and equal releases give equal observations.
* **Read it before modelling steps that other domains can see halfway.** It is reported to cover requests that are not atomic, which our model does not.
