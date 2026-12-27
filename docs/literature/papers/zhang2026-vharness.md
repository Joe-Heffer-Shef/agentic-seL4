# vHarness: Formally Verifying AI Agent Harnesses via a Microkernel Architecture

* **Authors:** Hengbin Zhang, Dong Du, Erhu Feng, Ming Fu, Yubin Xia, Haibo Chen
* **Year and venue:** 2026, arXiv preprint
* **Link:** [arXiv:2612.20556](https://arxiv.org/abs/2612.20556)
* **Found by:** hand, after the [P1 automated review](../reports/2026-12-22-p1-automated-review.md)
* **Read:** tool summary only (an automated extraction from the full text, and a tool’s answers to questions about the paper)
* **Relevant to:** both

## Summary

Moves the control logic of an agent harness into a small verified kernel for each session, and leaves input and output to unverified services.

## Assumptions and threat model

The host is modelled, and its adapters are checked by static analysis. Plugins or subprocesses that make system calls directly are left to existing sandboxes.

## Evidence

Verus proofs of 14,320 lines of executable Rust. The property is “async safety”: for example, that no file changes after the user cancels. Overhead is about 1 ms per turn.

## Limitations

“Microkernel” describes the structure of the harness. It is not an operating system kernel and does not isolate processes.

## Relevance to agentic-seL4

Its proofs cover running code, so do not claim that existing proofs about agents cover only models. Isolation is the part it leaves out, and a verified harness on a verified sandbox would fit together.
