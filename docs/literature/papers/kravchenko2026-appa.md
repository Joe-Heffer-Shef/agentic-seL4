# APPA: Recoverable Information-Flow Control for Real-World LLM Agents

* **Authors:** Arseny Kravchenko, Vadim Liventsev, Innokentii Konstantinov, Ildar Iskhakov, Matvey Kukuy
* **Year and venue:** 2026, arXiv preprint
* **Link:** [arXiv:2607.24625](https://arxiv.org/abs/2607.24625)
* **Found by:** [P1 automated review](../reports/2026-12-22-p1-automated-review.md)
* **Read:** tool summary only (an automated extraction from the full text, and a tool’s answers to questions about the paper)
* **Relevant to:** sandbox

## Summary

A monitor at the tool gateway tracks labels that are never lowered. When it blocks a call, it offers a way forward: a prerequisite, a sanitiser, approval for that call, or a disposable child branch.

## Assumptions and threat model

The model is untrusted. The monitor, tool contracts, sanitisers and schema validators are trusted. Covert timing channels are out of scope.

## Evidence

Attack success was 0% in the guarded runs. On the authors’ own Bench-Corp, usefulness fell from 88.0% to 56.5% without child branches. Confinement to a branch is proved by hand for an abstract model.

## Limitations

A return schema limits the shape of a result and not its meaning, so a manipulated child can still pick a wrong allowed value. The attacks do not adapt to the defence, and one of the two benchmarks is the authors’ own.

## Relevance to agentic-seL4

Bears on usefulness under policy (S4, metric A3). A child domain that takes the taint and returns a value of fixed shape through a sanitiser would be the seL4 counterpart. It is an option to weigh, and not part of the specification.
