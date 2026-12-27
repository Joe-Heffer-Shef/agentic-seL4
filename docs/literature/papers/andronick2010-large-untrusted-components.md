# Towards Proving Security in the Presence of Large Untrusted Components

* **Authors:** June Andronick, David Greenaway, Kevin Elphinstone
* **Year and venue:** 2010, Systems Software Verification (USENIX workshop)
* **Link:** [Paper](https://usenix.org/legacy/event/ssv10/tech/full_papers/Andronick.pdf)
* **Found by:** [P3 seL4 proofs search](../reports/2026-12-27-p3-automated-review.md)
* **Read:** abstract, and the full text through a tool’s answers to questions
* **Relevant to:** sandbox and proofs

## Summary

Designs a device on seL4 that connects one terminal to one of several classified networks at a time, and proves that data does not pass from one network to another. A small trusted router manager deletes the untrusted router, clears its memory, creates it again and grants it the next network.

## Assumptions and threat model

Untrusted components may do anything that their capabilities allow. The hardware, compiler, assembly and boot code are assumed correct. Timing channels are excluded.

## Evidence

Isabelle/HOL, on a model of the design in which components have capabilities and data can contaminate them.

## Limitations

The model is not connected to the kernel’s proofs or to code. The authors leave both open, and also the proof that the trusted component’s code does what the model says.

## Relevance to agentic-seL4

* **The closest system to ours in the results:** a trusted component changes the permissions of untrusted ones while the system runs.
* **It destroys the untrusted component at every change.** Our monitor keeps the agent running and tracks what it has read, which needs labels.
* **What it leaves open is what we are doing**: `THM-11` connects the model to the monitor’s code.
