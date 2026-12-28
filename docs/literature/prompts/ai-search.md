# AI search prompts

For tools such as Elicit, Undermind or Consensus. P1, P3, P5, P7 and P8 have been run (see [`reports/`](../reports/)). The others have not, so expect to adjust them after the first results.

## P1: Sandboxing AI agents

```text
What system-level methods have been proposed to isolate or sandbox LLM-based agents that use tools or run code? Include operating system, container, microVM, WebAssembly and capability-based approaches. For each paper, give the threat model, the enforcement mechanism, how it was evaluated, and whether any security property was formally verified. Exclude work that relies only on model alignment or prompt filtering. Focus on 2023 onwards.
```

## P2: Permissions and information flow for agents

```text
How have capabilities, least privilege, taint tracking or information flow control been used to limit the damage from prompt injection and data exfiltration in LLM agents? Compare how each approach grants, narrows and revokes permissions, how it handles declassification, and what it costs in task success.
```

## P3: seL4 proofs and dynamic policies

This replaced a broader prompt about everything proved since 2009, which was never run.

```text
Which formal proofs about seL4, or systems built on it, cover integrity, confidentiality or information flow, and which of them assume an access control policy that is fixed while the system runs? What work extends such proofs to capabilities granted or revoked at run time, or to user-level servers and component frameworks such as CAmkES and Microkit? State the assumptions, the kernel configuration and what was left unproved.
```

## P4: Verified capability revocation

```text
What formal models and machine-checked proofs exist for delegating and revoking capabilities in operating systems or hardware, including seL4, CHERI and other capability systems? Focus on transitive revocation, shared memory, and clearing data before reuse.
```

## P5: Confidentiality and refinement to C code

This replaced a broader prompt about information flow security with declassification, which was never run.

```text
Under what conditions is information flow security preserved by refinement from an abstract model to an implementation, such as C code? Focus on machine-checked work where the policy changes at run time or some information is deliberately released, including bounded-deducibility security, intransitive noninterference and dynamic policies. For each paper, state the security property, how nondeterminism is handled, the conditions on the refinement relation, and the system verified.
```

## P6: AI-assisted theorem proving for systems code

```text
How well do large language models generate or repair proofs in Isabelle/HOL, particularly for large systems verification projects such as seL4's l4v? Report the benchmark, model, success rate, compute budget and steps taken to avoid training data contamination. Include comparable work in Rocq (Coq) and Lean where it concerns software verification.
```

## P7: Confidentiality for a system built from parts

```text
How have machine-checked proofs established confidentiality (noninterference or information flow security) for a whole system composed of separate components, such as a trusted monitor or kernel, partly trusted servers and untrusted clients that communicate by message passing and shared memory? For each paper, give the compositionality theorem, what must be proved or assumed about each component, how untrusted components are modelled, how asynchronous or delayed replies are handled, the proof assistant, and the system verified.
```

## P8: Relevant papers by our co-authors

The authors are the project team and its collaborator, as an early draft of `CITATION.cff` (#7) listed them. Of these, only Joe Heffer is an author of this repository. Use a tool that can search by author or ORCID iD.

```text
For each author listed below (match on ORCID iD where given, otherwise on affiliation), find publications relevant to any of: information flow security or noninterference; refinement and verification of operating systems, concurrent or distributed systems; interactive theorem proving in Isabelle/HOL; machine learning or language models for theorem proving; security of AI agents; capability-based access control. For each paper, give the topic it matches, the main result, whether it is machine-checked and in which tool, and links to any proof or code artefacts. Exclude unrelated work by the same authors.

Authors:
- Joe S. T. Heffer, The University of Sheffield, ORCID 0000-0001-8733-1117
- Andrei Popescu, The University of Sheffield, ORCID 0000-0001-8747-0619
- Shaun Thomas Edward Donnelly, The University of Sheffield, ORCID 0000-0001-6315-3248
- Michael Foster, The University of Sheffield, ORCID 0000-0001-8233-9873
- Brijesh Dongol, University of Surrey, ORCID 0000-0003-0446-3507
- Toby Murray, The University of Melbourne, ORCID 0000-0002-8271-0289
- Cezary Kaliszyk, The University of Melbourne, ORCID 0000-0002-8273-6059
- Marco Valentino, The University of Sheffield, ORCID 0000-0002-9959-8385
- Nikos Aletras, The University of Sheffield, no ORCID iD
- Aryan Pasikhani, The University of Sheffield, ORCID 0000-0003-3181-4026
- Dmitrij Szamozvancev, The University of Sheffield, ORCID 0000-0002-5436-6302
- Daniel Luckhardt, University of Surrey, no ORCID iD
- Fortunat Rajaona, University of Surrey, ORCID 0000-0003-4902-9800
- Atsuki Yamaguchi, The University of Sheffield, ORCID 0000-0001-8327-7598
- Marcos Tileria, University of Surrey, no ORCID iD
- Fabian Krause, University of Surrey, no ORCID iD
- Fakher Mohammed, University of Surrey, no ORCID iD
- Gerwin Klein, Proofcraft, ORCID 0000-0001-8883-0559
```
