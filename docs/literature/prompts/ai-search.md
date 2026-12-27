# AI search prompts

For tools such as Elicit, Undermind or Consensus. P1 and P7 have been run (see [`reports/`](../reports/)). The others have not, so expect to adjust them after the first results.

## P1: Sandboxing AI agents

```text
What system-level methods have been proposed to isolate or sandbox LLM-based agents that use tools or run code? Include operating system, container, microVM, WebAssembly and capability-based approaches. For each paper, give the threat model, the enforcement mechanism, how it was evaluated, and whether any security property was formally verified. Exclude work that relies only on model alignment or prompt filtering. Focus on 2023 onwards.
```

## P2: Permissions and information flow for agents

```text
How have capabilities, least privilege, taint tracking or information flow control been used to limit the damage from prompt injection and data exfiltration in LLM agents? Compare how each approach grants, narrows and revokes permissions, how it handles declassification, and what it costs in task success.
```

## P3: seL4 proofs and dynamic policies

```text
What has been formally proved about seL4 since the 2009 functional correctness proof, including integrity, information flow, binary correctness, multicore and MCS? Which results assume a static access control policy, and what work addresses capabilities that are granted or revoked at run time? State the assumptions and the verified configurations.
```

## P4: Verified capability revocation

```text
What formal models and machine-checked proofs exist for delegating and revoking capabilities in operating systems or hardware, including seL4, CHERI and other capability systems? Focus on transitive revocation, shared memory, and clearing data before reuse.
```

## P5: Information flow security with declassification

```text
What methods exist for proving information flow security in Isabelle/HOL or similar proof assistants when some information may be deliberately released? Include bounded-deducibility security, intransitive noninterference and dynamic policies. For each, describe the system verified and whether the property is preserved by refinement.
```

## P6: AI-assisted theorem proving for systems code

```text
How well do large language models generate or repair proofs in Isabelle/HOL, particularly for large systems verification projects such as seL4's l4v? Report the benchmark, model, success rate, compute budget and steps taken to avoid training data contamination. Include comparable work in Rocq (Coq) and Lean where it concerns software verification.
```

## P7: Confidentiality for a system built from parts

```text
How have machine-checked proofs established confidentiality (noninterference or information flow security) for a whole system composed of separate components, such as a trusted monitor or kernel, partly trusted servers and untrusted clients that communicate by message passing and shared memory? For each paper, give the compositionality theorem, what must be proved or assumed about each component, how untrusted components are modelled, how asynchronous or delayed replies are handled, the proof assistant, and the system verified.
```
