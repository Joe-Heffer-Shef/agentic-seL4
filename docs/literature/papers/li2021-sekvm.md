# A Secure and Formally Verified Linux KVM Hypervisor

* **Authors:** Shih-Wei Li, Xupeng Li, Ronghui Gu, Jason Nieh, John Zhuang Hui
* **Year and venue:** 2021, IEEE Symposium on Security and Privacy
* **Link:** [doi:10.1109/SP40001.2021.00049](https://doi.org/10.1109/SP40001.2021.00049)
* **Found by:** [P5 refinement search](../reports/2026-12-27-p5-automated-review.md)
* **Read:** abstract, and most of the full text through a tool’s answers to questions
* **Relevant to:** proofs

## Summary

Proves that virtual machines on a modified KVM hypervisor keep their data private, on several processors. Data that is released on purpose is replaced in the proof by values from an oracle.

## Assumptions and threat model

The hypervisor’s host and the other virtual machines are untrusted. Side channels are excluded. The compiler is trusted.

## Evidence

Coq. The core is about 3,400 lines of C and 400 of assembly, in 34 layers. Each layer’s specification has to include everything that its code releases.

## Limitations

Only the core is proved. The report notes later criticism that the oracles make the overall guarantee hard to read.

## Relevance to agentic-seL4

* **The closest system to ours in the results** with C code and release that happens at run time.
* **Its warning is about steps that look like one but are several.** Joining two writes to shared memory into one step hides what another processor could see in between. We are safe from this inside the monitor because it has the highest priority on one core. That argument does not cover a tool server that writes to a shared buffer, unless each step in the model is small enough.
