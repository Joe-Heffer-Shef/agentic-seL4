# A Case Study in Information Flow Refinement for Low Level Systems

* **Authors:** Roberto Guanciale, Christoph Baumann, Pablo Buiras, Mads Dam, Hamed Nemati
* **Year and venue:** 2022, Lecture Notes in Computer Science
* **Link:** [doi:10.1007/978-3-031-08166-8_4](https://doi.org/10.1007/978-3-031-08166-8_4)
* **Found by:** [P5 refinement search](../reports/2026-12-27-p5-automated-review.md)
* **Read:** full text, except the last proof in detail
* **Relevant to:** proofs

## Summary

Applies the theory of [Baumann and others](baumann2021-information-flow-refinement.md) to a small key manager on a separation kernel. The model says what may be released. A refinement is acceptable if an observer of the implementation learns nothing more.

## Assumptions and threat model

Attackers are processes with unknown behaviour that can watch the memory they share while another process runs. The kernel’s properties are assumed.

## Evidence

Proofs on paper.

* A refinement is acceptable exactly when any two runs that look the same in the model, one of which is implemented, have implementations that also look the same (Proposition 4).
* The key manager is secure in the model and leaks its key once caches and time are added. Cache colouring or constant-time code repairs this.

## Limitations

The conditions do not carry over from one step to the next by themselves. A countermeasure that is safe once leaks when the key manager is called twice. The authors say that the property protects only secrets that the model already has.

## Relevance to agentic-seL4

* **It names our main risk.** Whatever a domain can see in the real system and not in the model is outside the theorem, unless we show that it depends on nothing secret.
* **It gives the right test for adding detail** to the model, such as failures or time.
* **`credential-store` resembles its key manager**: a trusted server that holds a secret and answers an untrusted client.
