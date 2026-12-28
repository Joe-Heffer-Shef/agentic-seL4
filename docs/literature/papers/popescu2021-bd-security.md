# Bounded-Deducibility Security

* **Authors:** Andrei Popescu, Thomas Bauereiss, Peter Lammich
* **Year and venue:** 2021, Interactive Theorem Proving (invited paper)
* **Link:** [doi:10.4230/LIPIcs.ITP.2021.3](https://doi.org/10.4230/LIPIcs.ITP.2021.3)
* **Found by:** [P7 automated review](../reports/2026-12-27-p7-automated-review.md)
* **Read:** the conditions of the composition theorems, in the Isabelle sources ([BD Security Compositional](https://isa-afp.org/entries/BD_Security_Compositional.html), at commit `fa30b56` of the Archive of Formal Proofs mirror for Isabelle2025-2); the paper through a tool’s answers to questions
* **Relevant to:** proofs

## Summary

A framework for stating how much an observer may deduce about secrets, and for proving it one step at a time. It includes theorems for joining components that have each been proved secure. These were first published for [CoSMeDis](https://doi.org/10.1109/SP.2017.24), a distributed social network.

## Assumptions and threat model

Every component must be proved to meet its own policy. There is no place for a component that runs arbitrary code. Components communicate by taking a step together.

## Evidence

Isabelle/HOL. Theorem 5 of the paper joins two components (`BD_Security_TS_Comp` in the sources), and Theorem 7 joins any finite number (`BD_Security_TS_Network`). Both need these conditions, among others:

* **Every communication is observable** (`isCom1_\<gamma>1`, `isCom_\<gamma>`). The observer need not see the content, but does see that it happened.
* **One component is the source of all secrets** (`isCom2_V2`, `\<phi>_source`). The others handle secrets only when they communicate with it. The paper calls this the main limitation.

## Limitations

The paper does not cover delayed replies as such, though a pending call could be kept as part of a component’s state. It says that shared memory can be expressed, but has no separate theorem for it.

## Relevance to agentic-seL4

* **The composition theorem does not fit agents.** A tainted agent can decide whether to call a tool by looking at a secret. If the call itself is observable, the agent alone is already insecure. `THM-08` and `THM-09` hide what happens above the observer’s level, including whether it happened.
* **There is more than one source of secrets** in our system: every labelled store and buffer, and whatever the tools hold.
* **The basic framework, without composition, still fits** the bound on what a sanitiser releases. `proofs/afp/` does this for whole runs ([#61](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/61), [#68](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/68)).
