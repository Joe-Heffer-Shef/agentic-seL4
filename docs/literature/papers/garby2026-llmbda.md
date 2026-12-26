# The LLMbda Calculus: AI Agents, Conversations, and Information Flow

* **Authors:** Zac Garby, Andrew D. Gordon, David Sands
* **Year and venue:** 2026, arXiv preprint
* **Link:** [arXiv:2602.20064](https://arxiv.org/abs/2602.20064)
* **Found by:** [P1 automated review](../reports/2026-12-22-p1-automated-review.md)
* **Read:** tool summary only (an automated extraction from the full text, and a tool’s answers to questions about the paper)
* **Relevant to:** proofs

## Summary

A lambda calculus for writing agents, in which every value carries a label. Its interpreter, written in Lean, is also the program that calls the model.

## Assumptions and threat model

The attacker chooses untrusted inputs. The labels on tools and the checks where data leaves are trusted, and the call to the model is treated as an oracle.

## Evidence

Lean 4 proofs of probabilistic noninterference that does not cover termination, for the whole calculus, including generated code. In the AgentDojo banking suite, 2 of 1,296 attacked runs succeeded. The authors also describe leaks in CaMeL’s interpreter, such as one through a branch that is not taken.

## Limitations

The two successful attacks passed through `endorse`, which raises trust on purpose. Only one of AgentDojo’s four suites was used.

## Relevance to agentic-seL4

Compare its treatment of `endorse` with `THM-08` and `THM-09`. Ours concern the release of secrets, and `endorse` concerns trust. The leaks in CaMeL matter if CaMeL is chosen as a policy-layer baseline.
