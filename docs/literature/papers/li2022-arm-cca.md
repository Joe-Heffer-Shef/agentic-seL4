# Design and Verification of the Arm Confidential Compute Architecture

* **Authors:** Xupeng Li, Xuheng Li, Christoffer Dall, Ronghui Gu, Jason Nieh, Yousuf Sait, Gareth Stockwell
* **Year and venue:** 2022, USENIX Symposium on Operating Systems Design and Implementation
* **Link:** [PDF](https://www.usenix.org/system/files/osdi22-li.pdf)
* **Found by:** [P7 automated review](../reports/2026-12-27-p7-automated-review.md)
* **Read:** tool summary only (a tool’s answers to questions about most of the full text)
* **Relevant to:** proofs

## Summary

Verifies the firmware monitor that protects virtual machines, called Realms, from the hypervisor that manages them.

## Assumptions and threat model

The hypervisor and the Realms are untrusted and can run any code. The proof does not depend on how they are written. According to the search report, some initialisation assembly and a cryptographic library are trusted.

## Evidence

Coq. The monitor’s specification is shown to simulate an ideal system in which each Realm has its own memory and registers. Six rules in the ideal system list how data may leave a Realm.

## Limitations

The security result is described in prose and not as a numbered theorem. Noninterference is rejected, because the hypervisor may take memory back without asking. No separately verified components are joined.

## Relevance to agentic-seL4

* **A precedent for one proof about the whole system**, with untrusted parties limited only by what the monitor lets them reach. The recommendation for tool servers follows this pattern.
* **Releases are explicit steps of the ideal system**, as with `declassify` in `THM-09`.
