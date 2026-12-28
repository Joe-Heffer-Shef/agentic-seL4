# P1: Sandboxing AI agents (automated review, 2026-12-22)

* **Prompt or search string:** P1
* **Tool and mode:** an automated review by an AI agent, which searched OpenAlex, Crossref and arXiv, and followed citations from six papers. Semantic Scholar refused every query
* **Run by:** an AI agent
* **Filters:** 2023 onwards; research papers and preprints in English
* **Results:** 2,956 unique records found, 760 screened by title and abstract, 334 kept, 85 read in detail (6 of them from the abstract only)
* **Link to the run:** not public

## Query as run

P1 was given as the question, almost word for word:

```text
What system-level methods have been proposed to isolate or sandbox LLM-based agents that use tools or run code? Covers operating-system, container, microVM, WebAssembly and capability-based approaches (also information-flow control and reference-monitor designs enforced outside the model). For each paper: threat model, enforcement mechanism, evaluation, and whether any security property was formally verified. Focus 2023 onwards.
```

The agent turned it into 32 searches, such as `capability-based security LLM agents`, `agent "information flow control"` and `agent formally verified security`.

## Summary

Of the 85 papers, 21 report a machine-checked or model-checked result, mostly about a model or one small component. None of the 85 verifies the implementation of an operating system, container or virtual machine boundary built for agents. That supports the gap this project aims at, in that narrow form only: vHarness, which the search missed, verifies running code for an agent harness.

One paper uses seL4, with permissions fixed at boot. Execution isolation and control of information flow are mostly studied apart, and few designs do both.

Attack success rates cannot be compared between papers, because the benchmarks and threat models differ. The 85 were not a random sample, so 21 of 85 does not show how common verification is.

## Papers kept

| Paper | Why it matters | Notes |
| --- | --- | --- |
| Maysara Alhindi, 2026, Taming AI Agents with seL4 | The closest work: agents and tools on seL4, with permissions fixed at boot | [Notes](../papers/alhindi2026-sel4-agents.md) |
| Arseny Kravchenko, 2026, APPA: Recoverable Information-Flow Control for Real-World LLM Agents | What a taint that never lowers costs, and one way to recover | [Notes](../papers/kravchenko2026-appa.md) |
| Zac Garby, 2026, The LLMbda Calculus: AI Agents, Conversations, and Information Flow | Machine-checked noninterference for an agent and its harness | [Notes](../papers/garby2026-llmbda.md) |
| Meghana Aparna Sistla, 2026, Tether: Verified Stateful Policy Engine for System-Level Monitoring of Agents | Machine-checked invariants of a policy engine | [Notes](../papers/sistla2026-tether.md) |
| Hengbin Zhang, 2026, vHarness: Formally Verifying AI Agent Harnesses via a Microkernel Architecture | Verified running code for an agent harness. Added by hand, as the search missed it | [Notes](../papers/zhang2026-vharness.md) |
| Nils Lukas, 2026, DP-Bits: Bounding the Influence of Untrusted Data on AI Agent Planners with Priced Guidance | A budget in bits for untrusted data | [Notes](../papers/lukas2026-dp-bits.md) |
| Vishnu Asutosh Dasu, 2026, Trident: A Tri-LLM Architecture for Securing Dynamic Agentic AI Systems | The same idea, with proofs in Lean | [Notes](../papers/dasu2026-trident.md) |
| Rahul Marchand, 2026, Quantifying Frontier LLM Capabilities for Container Sandbox Escape | Known escapes for the container baseline | [Notes](../papers/marchand2026-sandbox-escape-bench.md) |

## Gaps and follow-up

* The search did not ask how permissions are revoked or changed at run time, so it is no evidence that this part of the design is new. P2, P3 and P4 cover it and have not been run.
* It missed at least one relevant preprint, vHarness, posted nine days earlier.
* 249 papers that passed screening were not read beyond the abstract, and 198 marked “maybe” were not revisited.

## Tool output

Not copied here, because it quotes abstracts and full texts. Language models did the screening and extraction, and little of it was checked. In a later check of seven of the papers, mostly through tool summaries, the main points held. One entry was wrong: it said that Trident bounds leakage, and Trident bounds an attacker’s influence.
