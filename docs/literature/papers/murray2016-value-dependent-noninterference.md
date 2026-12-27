# Compositional Verification and Refinement of Concurrent Value-Dependent Noninterference

* **Authors:** Toby Murray, Robert Sison, Edward Pierzchalski, Christine Rizkallah
* **Year and venue:** 2016, IEEE Computer Security Foundations Symposium
* **Link:** [doi:10.1109/CSF.2016.36](https://doi.org/10.1109/CSF.2016.36)
* **Found by:** [P7 automated review](../reports/2026-12-27-p7-automated-review.md)
* **Read:** the composition theorem, in the Isabelle sources ([Dependent SIFUM Type Systems](https://isa-afp.org/entries/Dependent_SIFUM_Type_Systems.html)); the rest through a tool summary
* **Relevant to:** proofs

## Summary

Proves that threads which share memory leak nothing together, by proving each thread on its own. A thread states what it assumes about the others and what it guarantees to them. The sensitivity of a variable can depend on the value of another. [COVERN](https://doi.org/10.1109/EuroSP.2018.00010) (2018) turns the method into a program logic.

## Assumptions and threat model

Every thread must be proved secure and must keep to its guarantees. There is no place for a thread that runs arbitrary code.

## Evidence

Isabelle/HOL. `sifum_compositionality_cont` says that a program is secure if every thread is secure (`com_sifum_secure`) and the assumptions and guarantees are respected (`sound_mode_use`). The companion entry on refinement carries the property to a more concrete program.

## Limitations

According to the search report, COVERN’s case study is a model of an input device on seL4, not the C code or the kernel, and delayed replies are not addressed.

## Relevance to agentic-seL4

Not suited to the whole system, because agents cannot be proved. The style suits the two servers that have to be trusted: each gets a short contract, and the main proof uses only the contract.
