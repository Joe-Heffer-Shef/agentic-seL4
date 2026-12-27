# Relativising Integrity and Robustness: Prompt Injection and Partitioned Enclaves (Extended Version)

* **Authors:** Brijesh Dongol
* **Year and venue:** 2026, arXiv preprint
* **Link:** [arXiv:2611.29802](https://arxiv.org/abs/2611.29802)
* **Found by:** [P8 co-author search](../reports/2026-12-27-p8-co-authors.md)
* **Read:** abstract, and most of the full text through a tool’s answers to questions
* **Relevant to:** sandbox and proofs

## Summary

Extends relative security from leaks to effects. Relative integrity says that whatever an attacker makes a system do, the reference system could also do with the same trusted inputs. Relative robustness asks the same reference runs to explain both the leak and the effects.

## Assumptions and threat model

As in [the paper on prompt injection](dongol2026-prompt-injection.md) for agents. For enclaves, the C compiler and the hardware are trusted.

## Evidence

Isabelle/HOL. Common agent defences are judged by all three properties. A fence at the untrusted read satisfies all three. An allow-list satisfies relative security only. The enclave programs are C code, brought into Isabelle with AutoCorres2.

## Limitations

The verdicts are about models of the attacks. Side channels, timing and availability are not covered. Tool servers are not modelled as separate components. The proofs are to be made public, with no link yet.

## Relevance to agentic-seL4

* **We have no integrity theorem for agents.** Our theorems limit what leaves, and not what an agent under attack can change with the rights it still has. This is a candidate property if that becomes a goal.
* **It links C code to a security property with AutoCorres2**, which `proofs/refinement/` also uses. See how it does so before writing the contracts for `credential-store` and the sanitiser.
