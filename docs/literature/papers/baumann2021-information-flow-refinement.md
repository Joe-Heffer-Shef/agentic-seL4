# On Compositional Information Flow Aware Refinement

* **Authors:** Christoph Baumann, Mads Dam, Roberto Guanciale, Hamed Nemati
* **Year and venue:** 2021, IEEE Computer Security Foundations Symposium
* **Link:** [doi:10.1109/CSF51468.2021.00010](https://doi.org/10.1109/CSF51468.2021.00010)
* **Found by:** [P7 automated review](../reports/2026-12-27-p7-automated-review.md)
* **Read:** abstract. The definitions and main results were read in the [2022 case study](guanciale2022-refinement-case-study.md), which repeats them
* **Relevant to:** proofs

## Summary

Asks when a more detailed system reveals no more than its abstract model allows. The abstract model serves as the statement of what may be released.

## Assumptions and threat model

The observer remembers everything it has seen. What it can see is part of the model.

## Evidence

Proofs on paper, according to the search report. A refinement reveals no more than the model exactly when any two runs that look the same in the model, one of which is implemented, have implementations that look the same.

## Limitations

The conditions do not carry over from one step to the next in general. A stronger form, which relates pairs of states before and after a step, does.

## Relevance to agentic-seL4

Our model has no open choices, so equal behaviour in the model carries over directly for anything that the relation ties to the model. This paper matters for what the relation leaves out, such as how long a request takes or whether it fails.
