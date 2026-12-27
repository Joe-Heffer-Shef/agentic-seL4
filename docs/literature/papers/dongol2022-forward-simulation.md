# Weak Progressive Forward Simulation Is Necessary and Sufficient for Strong Observational Refinement

* **Authors:** Brijesh Dongol, Gerhard Schellhorn, Heike Wehrheim
* **Year and venue:** 2022, International Conference on Concurrency Theory (CONCUR)
* **Link:** [doi:10.4230/LIPIcs.CONCUR.2022.31](https://doi.org/10.4230/LIPIcs.CONCUR.2022.31)
* **Found by:** [P8 co-author search](../reports/2026-12-27-p8-co-authors.md)
* **Read:** abstract, and the full text through a tool’s answers to questions
* **Relevant to:** proofs

## Summary

Asks which kind of simulation proof carries over security properties that compare several runs (hyperproperties). Noninterference is one of them.

## Assumptions and threat model

The concrete and abstract systems are transition systems, and a scheduler that can react to what has happened controls the order of steps.

## Evidence

Proofs on paper. Strong observational refinement keeps all hyperproperties. With infinite runs, ordinary forward simulation is not enough for it. It becomes equivalent once a condition on progress is added.

## Limitations

The proofs are not machine-checked.

## Relevance to agentic-seL4

* **`crun_simulates` in `THM-11` is not affected.** It matches each step with exactly one step of a deterministic model, over finite runs.
* **It matters if the model gains steps that the C code does not match one to one**, or if a theorem about runs that never end is wanted. It belongs with search P5 (#33).
