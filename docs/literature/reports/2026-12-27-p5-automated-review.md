# P5: When confidentiality survives refinement to C code (automated review, 2026-12-27)

* **Prompt or search string:** P5
* **Tool and mode:** an automated review by an AI agent, which searched OpenAlex, Semantic Scholar, Crossref and arXiv
* **Run by:** an AI agent
* **Filters:** none
* **Results:** 1,471 records after duplicates were removed. 208 were screened by title and abstract, 86 were relevant, and details were taken from 25. We kept 7
* **Link to the run:** not public

## Query as run

```text
Under what conditions is information flow security preserved by refinement from an abstract model to an implementation, such as C code? Focus on machine-checked work where the policy changes at run time or some information is deliberately released, including bounded-deducibility security, intransitive noninterference and dynamic policies. For each paper, state the security property, how nondeterminism is handled, the conditions on the refinement relation, and the system verified.
```

The agent turned it into 17 searches, such as `"information flow" security preserving refinement` and `noninterference refinement proof seL4 C implementation`, and followed citations.

## Summary

**Confidentiality survives the step from our model to the C code, for what tools receive.** `THM-11` already proves this from its assumptions, and the literature supports the way it does so. Refinement loses confidentiality when a model leaves a choice open and the code settles it by looking at a secret. Our model leaves none open.

**The guarantee has limits that `THM-11` should state or remove.** It covers only what tools receive, only runs in which no request fails, and only steps that match one to one. The second matters most: a tool server that is not trusted can make a request fail, and so signal a secret.

No paper found carries confidentiality to C code for a system whose policy changes at run time and which also releases data on purpose. The closest is a [hypervisor](../papers/li2021-sekvm.md) with a fixed policy and release at run time.

## Why confidentiality carries over

The papers give sufficient conditions, and `THM-11` meets them:

| Condition in the papers | In `THM-11` |
| --- | --- |
| The model leaves no choice open that a domain can see ([Murray 2012](../papers/murray2012-kernel-noninterference.md), [Nickel](../papers/sigurbjarnarson2018-nickel.md)) | Met. Each step of the model is a function of the state and the request |
| Every step of the code matches a step of the model (all) | Assumed as `monitor_step` and `outside_step`. The first is proved for the six operations, if platform calls work. The second is false for the current tool servers |
| States that look the same in the model look the same in the code ([Costanzo 2016](../papers/costanzo2016-certikos-security.md), [Sun 2025](../papers/sun2025-security-preserving-refinement.md)) | Met for what a tool has received, by `rel_received`. Not stated for what a domain sees |
| The model includes all that the code releases ([Li 2021](../papers/li2021-sekvm.md), [Guanciale 2022](../papers/guanciale2022-refinement-case-study.md)) | Met if no request fails. Time is left out on purpose |

The argument is short. Two runs with the same requests, and with secrets that the observer may not know, look the same in the model by `THM-09`. Each C run stays related to its model run. What a tool has received is read off the model, so it is the same in both C runs.

`THM-11` describes the C code as a function, which AutoCorres2 does not give directly. This is not a gap in the argument. It holds just as well if a step of the code has several possible results, as long as every one of them is related to the model’s single result. The theorems about the six operations already say that.

## What THM-11 should add

This is our analysis, for Joe-Heffer/agentic-seL4#155. The papers suggest where to look, and none of them discusses our system.

1. **Say that failures can carry a secret, and decide what to do about it.** The theorem compares two runs in which every platform call works. Whether one works can depend on a secret:
   * To take `write` or `call` on a tool away, the monitor [waits for the tool’s server](../../spec/sandbox.md#waiting-for-a-tool-server). If the server does not answer, the clean-up fails and the client stays suspended for good.
   * A server outside the trusted code can choose not to answer because of a secret it has seen. A client that holds only `write` does not carry the server’s label, because only `read` and `call` taint. That client then falls silent, which others may notice. The supervisor also sees the error.
   * This gives at most one bit for each request that waits for a server, and an operator would see the failures. It is a covert channel, not a way to send files.
   * **We recommend stating it as a limit now**, next to timing. To close it, no client below the server’s label could be allowed to depend on the server’s answer. One way is to taint holders of `write` as well, which would make one-way tools less useful.
2. **Add an assumption about what a domain sees**, `rel_seen`, beside `rel_taint` and `rel_held`. The answers and errors that a domain gets in the running system should be the ones in the model’s `y_seen`. Without it, a difference such as an extra error code is hidden inside `outside_step`. With it, the theorem can also conclude that no domain below the secret’s label learns it, and not only that no tool does. `THM-09` proves that for the model already.
3. **State each step as a relation and not as a function**, so that the theorems from AutoCorres2 fit without choosing one result.
4. **Allow steps that the model does not see.** One step of a tool server in the model will be many instructions and kernel calls. Sun 2025 has a rule for such steps: they must leave the abstract state unchanged. Writes to a shared buffer are not of this kind, because the client can read the buffer half-way through. Each one needs its own step in the model.

Points 2 to 4 are easier to do while `outside_step` is being split up. None changes `THM-08` to `THM-10`.

## Checks on our own model

[Nickel](../papers/sigurbjarnarson2018-nickel.md) shows that a resource that runs out can carry a secret. The monitor has such limits: slots for each domain, and one pool of badged capabilities for all. If an agent could decide who gets the last one, whether a request `fits` would depend on a secret.

**We found no such channel when agents neither copy capabilities nor pass them on.** `fits` already requires both, because seL4 allows neither here. A copy matters even if it is never passed on, since it uses a slot. Without either, only the supervisor’s requests change taints, capabilities and used badges, because a domain already carries the label of whatever it can read or call. We tested this in the reference model: in 20,000 random runs, 314,353 actions by agents never changed any of them. With copying and passing allowed, 16,342 of 20,000 runs did change, so the test can detect it.

This is a test and not a proof. It could become a lemma: if agents make no copies and pass nothing on, two runs with the same requests either both fit or both do not. The part about taints needs an invariant: whoever holds `call` on a tool, or has a call pending there, already carries the tool’s label. The hypothesis that the second run fits could then be dropped from `THM-11`.

## Papers kept

| Paper | Why it matters | Notes |
| --- | --- | --- |
| Toby Murray, 2012, Noninterference for Operating System Kernels | Why refinement is enough if no visible choice is left open | [Notes](../papers/murray2012-kernel-noninterference.md) |
| David Costanzo, 2016, End-to-End Verification of Information-Flow Security | The condition on what looks the same, down to assembly | [Notes](../papers/costanzo2016-certikos-security.md) |
| Helgi Sigurbjarnarson, 2018, Nickel | Covert channels through limits, names and errors | [Notes](../papers/sigurbjarnarson2018-nickel.md) |
| Shih-Wei Li, 2021, A Secure and Formally Verified Linux KVM Hypervisor | C code with release at run time, and shared memory | [Notes](../papers/li2021-sekvm.md) |
| Huan Sun, 2025, Generalized Security-Preserving Refinement | Steps in the code that the model does not have | [Notes](../papers/sun2025-security-preserving-refinement.md) |
| Roberto Guanciale, 2022, A Case Study in Information Flow Refinement | What goes wrong when the code shows more than the model | [Notes](../papers/guanciale2022-refinement-case-study.md) |
| Christoph Baumann, 2021, On Compositional Information Flow Aware Refinement | The theory behind the case study | [Notes](../papers/baumann2021-information-flow-refinement.md) |

[Murray 2013](../papers/murray2013-sel4-information-flow.md), [Murray 2016](../papers/murray2016-value-dependent-noninterference.md) and [Popescu 2021](../papers/popescu2021-bd-security.md) were found again, and already have notes. The papers on compilers matter only if the C compiler is brought into the proof.

## Gaps and follow-up

* **Checked:** Guanciale 2022 was read in full. The tool could not get it, and we were given a copy. The other papers were read through a tool’s answers about their text, except Baumann 2021, whose definitions we read in the case study. The conditions of Sun 2025 were read in the Isabelle sources (`Refinement.thy`). No other proof was inspected.
* **Not read:** Baumann and others, 2018, Verifying System Level Information Flow Using Confidentiality-Preserving Refinement ([doi:10.60882/cispa.24612753](https://doi.org/10.60882/cispa.24612753)). The file is not public. The 2021 and 2022 papers are later work by the same group.
* The points about `THM-11` come from reading `Agentic_Refinement.thy` and the specification. Nothing was tried in Isabelle, and the channel through failures was not tried on the running system.
* 61 relevant papers were not examined further. The tool names a [2026 thesis](https://hdl.handle.net/11343/371614) on concurrent programs that may bear on the gaps.
* 6 of the 17 arXiv searches failed.

## Tool output

The report as the tool wrote it, without its list of references. It is unchecked unless stated above. It warns of errors in the printed conditions of Sun 2025. We compared them with the Isabelle sources: the subscripts are swapped, but the condition on the policy is right and the text around it is wrong.

### Abstract

This review asks when information flow security survives refinement to an implementation, especially where policy changes at run time or information is deliberately released. 25 of 86 included papers were extracted, 19 from full text. Trace or functional refinement is not enough in general. The proofs that transfer security add a condition: no domain-visible nondeterminism, a simulation that preserves indistinguishability, a coupling invariant for concurrency, or a specification that already captures everything the implementation releases. No extracted paper gives a refinement theorem to C for bounded-deducibility (BD) security; the BD systems rely on code generation.

### Methods

**Search.** OpenAlex, Semantic Scholar, Crossref and arXiv, searched 2026-12-27 with no date limits, 50 hits per source per query in the first round and 30 in follow-ups. There were 17 queries. The first five were:

* `"information flow" security preserving refinement`
* `noninterference refinement proof seL4 C implementation`
* `"bounded-deducibility security" verification`
* `"intransitive noninterference" refinement machine-checked`
* `declassification dynamic policies verified refinement 2>/dev/null` (the trailing text is a typing error that went into the query)

Twelve follow-up queries and citation snowballing covered concurrency, secure compilation and verified systems; all are listed in the search log. arXiv succeeded on 11 of 17 queries (rate limited), so recent preprints may be missing. Duplicates were merged by DOI or title.

**Screening.** A language model screened titles and abstracts. Included papers concern an information flow or confidentiality property, and at least one of: preservation under refinement or compilation; a machine-checked proof with dynamic, intransitive or declassifying policy; or a definition or method for such policies relevant to refinement. Excluded: integrity or correctness only; testing or ML without proof; protocol secrecy or differential privacy without an information flow policy. The top 180 records by search score were screened, then 28 more picked by hand from below the cut, often lacking abstracts and judged from the title.

**Selection for extraction.** Included papers were ranked within each approach by a language model. 25 of 86 were extracted. Four were then added by hand and four dropped; a separate file gives the reasons.

**Data extraction.** Security property, nondeterminism, refinement conditions, system verified and mechanisation. 19 used full text and 6 only the abstract or title.

| Stage | Records |
| --- | --- |
| Retrieved (before de-duplication) | 1541 |
| Unique | 1471 |
| Screened | 208 |
| Included | 86 |
| Data extracted | 25 |

### Results

#### Answer: the conditions

1. **The abstract property rules out domain-visible nondeterminism; then plain trace inclusion suffices.** If C's executions are a subset of A's, noninfluence and nonleakage of A carry to C ([Murray et al., 2012](https://doi.org/10.1007/978-3-642-35308-6_12); [Murray et al., 2013](https://doi.org/10.1109/sp.2013.35)).
2. **The simulation preserves indistinguishability, into a deterministic machine** ([Costanzo et al., 2016](https://doi.org/10.1145/2908080.2908100)).
3. **A step-mapped simulation keeps the event's domain, respects the interference relation and preserves indistinguishability** ([Zhao et al., 2017](https://doi.org/10.1109/tdsc.2017.2672983); [Sun et al., 2025](https://doi.org/10.1145/3719027.3765138); [Sigurbjarnarson et al., 2018](https://www.semanticscholar.org/paper/5310785f21e184b72d088aaeeb83a5ab948f2403)).
4. **The specification captures all information the implementation releases** ([Li et al., 2021](https://doi.org/10.1109/sp40001.2021.00049)).
5. **With shared memory and value-dependent classification, a coupling invariant relates the two runs** ([Murray et al., 2016](https://doi.org/10.1109/csf.2016.36); [Sison & Murray, 2021](https://doi.org/10.1017/s0956796821000162)).
6. **Without determinism, preserve the observer's ignorance through a paired simulation** ([Baumann et al., 2021](https://doi.org/10.1109/csf51468.2021.00010)), or index nondeterminism by an oracle that both levels treat consistently ([Ileri et al., 2024](https://doi.org/10.1109/csf61375.2024.00041)).

These are sufficient conditions from different formal settings. They are not shown to be necessary or interchangeable.

#### Verified systems with release or changing policy

Each entry gives the four items requested.

**[Li et al., 2021](https://doi.org/10.1109/sp40001.2021.00049) (SeKVM, Coq)**

* *Property:* noninterference over each principal's view of its private data. Deliberate release (page grant and revoke, MMIO data, power requests) is masked by "data oracles", applied and removed during execution.
* *Nondeterminism:* CPU interleaving abstracted by an event oracle under rely-guarantee conditions. A data oracle is a function of the reading principal's state but may yield any value.
* *Refinement:* each layer must be "security-preserving": its specification captures all information its implementation releases. For race-free shared objects the implementation's event observer groups must be a sublist of the specification's. Noninterference is proved on the top specification only.
* *System:* the 3.4K-line C and 400-line assembly core of multiprocessor KVM on Arm, through 34 layers. Compiler trusted.
* *Caveat:* data oracles have been criticised as leaving the end-to-end guarantee unclear ([Sun et al., 2025](https://doi.org/10.1145/3719027.3765138)).

**[Costanzo et al., 2016](https://doi.org/10.1145/2908080.2908100) (mCertiKOS, Coq)**

* *Property:* each step preserves equality of per-principal observation functions. The function can express declassification (such as an average of secrets) and depend on state.
* *Nondeterminism:* the low-level machine must be deterministic; specifications with visible nondeterminism fail unwinding.
* *Refinement:* simulation M ⊑ m, with m deterministic and its observations monotone, and states related to indistinguishable high states themselves indistinguishable.
* *System:* kernel in C and assembly, down to an x86 assembly model. The case study proves **pure isolation**, with IPC disabled and no declassification.

**[Sigurbjarnarson et al., 2018](https://www.semanticscholar.org/paper/5310785f21e184b72d088aaeeb83a5ab948f2403) (Nickel; Z3, metatheory in Coq)**

* *Property:* intransitive noninterference with a state-dependent event domain; DIFC downgrading through the intransitive policy.
* *Nondeterminism:* excluded; systems are deterministic, sequential state machines.
* *Refinement:* data refinement preserving outputs, plus both policies assigning the same domain along every trace.
* *System:* NiStar and NiKOS kernels, C checked at LLVM IR.
* *Limit:* the can-flow-to relation itself cannot change at run time.

**[Ileri et al., 2024](https://doi.org/10.1109/csf61375.2024.00041) (ConFs, Coq)**

* *Property:* relational noninterference between executions using the same oracle; a change of file owner removes the file from the equivalence.
* *Nondeterminism:* possibilistic over oracles that capture crashes and other choices.
* *Refinement:* abstract property, simulation for both users' programs, and oracles refining identically.
* *System:* crash-safe file system extracted to Haskell, not C. The file system proof is termination-insensitive, so the paper's probabilistic-confidentiality theorem does not apply to it.

#### Intransitive policies with static channels

| Paper | Property | Nondeterminism | Refinement conditions | System and level |
| --- | --- | --- | --- | --- |
| [Murray et al., 2013](https://doi.org/10.1109/sp.2013.35) | Nonleakage (intransitive) | No user-visible nondeterminism; unobservable kind remains | Trace inclusion | seL4, 8,830 lines of C (Isabelle) |
| [Murray et al., 2012](https://doi.org/10.1007/978-3-642-35308-6_12) | State-dependent noninfluence and nonleakage | Allowed only if invisible to domains | Trace inclusion | seL4 abstract specification, then unfinished |
| [Zhao et al., 2017](https://doi.org/10.1109/tdsc.2017.2672983) | Noninterference family, state-dependent event domain | Nondeterministic; unwinding covers all successors | State and event maps; silent steps stutter; same domains and policy | ARINC 653 specifications only, no code (Isabelle) |
| [Sun et al., 2025](https://doi.org/10.1145/3719027.3765138) | Intransitive noninterference by unwinding | Secret-independent scheduling; no visible nondeterminism in abstraction | Six simulation conditions, including preserving indistinguishability | ARINC 653 IPC and auction models, no C (Isabelle) |
| [Dam et al., 2013](https://doi.org/10.1145/2508859.2516702) (abstract only) | Information flow with an explicit channel | Not available | Not available | ARMv7 separation kernel, assembly (HOL4) |

Sun et al.'s printed conditions appear to have swapped subscripts and an inclusion that conflicts with the prose. Check the Isabelle sources ([Refine_IFS](https://github.com/IS2Lab/Refine_IFS)) before reusing them.

#### Bounded-deducibility security

BD security states that unless a trigger fires, the observer cannot narrow the secrets beyond a declared bound. Dynamic declassification windows are encoded in the bound ([Popescu et al., 2021](https://doi.org/10.4230/lipics.itp.2021.3)).

| Paper | Nondeterminism | Refinement | System (Isabelle) |
| --- | --- | --- | --- |
| [Popescu et al., 2020](https://doi.org/10.1007/s10817-020-09566-9) (CoCon) | Deterministic automaton; ∀∃ over traces | Informal argument only: restricted code generation gives a trace-isomorphic kernel | Conference system, specification to Scala |
| [Bauereiss et al., 2017](https://doi.org/10.1109/sp.2017.24) (CoSMeDis) | Deterministic nodes, interleaved network | Not addressed; code extraction | Distributed social platform, Scala kernel |
| [Popescu et al., 2021](https://doi.org/10.4230/lipics.itp.2021.3) (overview) | Possibilistic on I/O automata | Code refinement not addressed | The above and CoSMed |

The nearest tool is the Transport Theorem, which moves BD security between models when maps preserve secrets and observations, the trigger implies the new trigger, and bounds lift ([Popescu et al., 2021](https://doi.org/10.4230/lipics.itp.2021.3)). It is stated as a property-transfer result, not as a refinement theorem to code.

#### Concurrency, dynamic classification and compilers

| Paper | Property | Nondeterminism | Refinement conditions | System |
| --- | --- | --- | --- | --- |
| [Murray et al., 2016](https://doi.org/10.1109/csf.2016.36) | Timing-sensitive value-dependent noninterference; no declassification | Deterministic components, fixed schedule | Modes and memory preserved, others closed, new variables private, coupling invariant preserved | Small examples (Isabelle) |
| [Sison & Murray, 2021](https://doi.org/10.1017/s0956796821000162) | The same property | Deterministic threads, all schedules compared pairwise | As above with coupling invariant; source must not branch on secrets | Compiler to a RISC assembly; desktop compositor model (Isabelle) |
| [Murray et al., 2018](https://doi.org/10.1109/eurosp.2018.00010) | The same family | Step-matching bisimulation | Not addressed | Compositor input model, about 200 lines (Isabelle) |
| [Baumann et al., 2021](https://doi.org/10.1109/csf51468.2021.00010) | Ignorance-preserving refinement: concrete observer learns no more than abstract, so release is what the abstract leaks | Possibilistic; may be reduced subject to pairing | Well-formed, paired simulation; not sequentially compositional in general | Toy protocols, pen and paper |
| [Barthe et al., 2019](https://doi.org/10.1145/3371075) | Cryptographic constant time, static | Determinate from Clight down | Leakage-preserving or leakage-transforming simulations, including cube diagrams | CompCert fork, Clight to x86 (Coq) |
| [Wall & Meyer, 2025](https://doi.org/10.1145/3704887) | Speculative noninterference, static | Attacker-chosen directives | Simulation with directive transformation and constant-time cube | Compiler passes on a small language, pen and paper |
| [Rosemann et al., 2025](https://doi.org/10.1145/3763101) (abstract only) | Noninterference as a hyperproperty | Not available | Hyperproperty simulations | Optimisation passes (Rocq) |
| [Amorim et al., 2016](https://doi.org/10.3233/jcs-15784) | Termination-insensitive noninterference, static | Deterministic machines | Refinement matching event visibility and indistinguishability | Tagged machine model (Coq) |

#### Other extracted papers

* [Sun et al., 2018](https://doi.org/10.1109/access.2018.2815766) (abstract only): dynamic policies on a capability model in Isabelle; no implementation level mentioned.
* [Bossi et al., 2004](https://doi.org/10.1109/csfw.2004.14): downgrading in a process algebra, preserved by refinements that respect actions and low equivalence; pen and paper.
* [Mantel, 2001](https://doi.org/10.1109/secpri.2001.924289) (abstract only): refinement operators that preserve information flow properties.
* [Baumann et al., 2018](https://www.semanticscholar.org/paper/e610e60bc20f860377253a81592db0edd172cce5) and [Guanciale et al., 2022](https://doi.org/10.1007/978-3-031-08166-8_4): titles match the question closely, but no text or abstract could be retrieved. **Read these by hand.**

#### Research outputs

| Name | Type | Paper | Licence | Link |
| --- | --- | --- | --- | --- |
| Refine_IFS | software | Sun et al., 2025 | not checked | <https://github.com/IS2Lab/Refine_IFS> |
| BD Security and case studies | proofs | Popescu et al., 2021 | not checked | <https://www.isa-afp.org/entries/Bounded_Deducibility_Security.html> |
| COVERN | software | Murray et al., 2018 | not checked | <https://bitbucket.org/covern/covern/> |
| Nickel | software | Sigurbjarnarson et al., 2018 | not checked | <https://unsat.cs.washington.edu/projects/nickel/> |
| verified-ifc | proofs | Amorim et al., 2016 | not checked | <https://github.com/micro-policies/verified-ifc> |
| ConFrm | proofs | Ileri et al., 2024 | not checked | <https://github.com/Atalay-Ileri/ConFrm> |
| Rocq artifact | proofs | Rosemann et al., 2025 | not checked | <https://doi.org/10.5281/zenodo.16929228> |

### Discussion

**Summary of evidence.** The general pattern (preservation needs more than trace refinement once nondeterminism is visible) is consistent across settings. The specific conditions come mostly from one proof per setting.

**Gaps**, as far as the extracted papers show:

* No machine-checked theorem preserving BD security under refinement to C.
* No C-level system with a policy relation that itself changes at run time. SeKVM comes nearest, with dynamic release.
* Value-dependent classification is proved through compilation, but without declassification.
* Release with visible nondeterminism is treated only in the pen-and-paper ignorance-preserving account or by oracles.

These are not proof that no such work exists.

**Limitations of this review.** Screening, ranking and extraction were automated and unverified. 61 included papers were not extracted, among them CoSMed, work on architectural refinement and intransitive noninterference, classic confidentiality-preserving refinement, and a 2026 thesis on concurrent information flow security ([Jackson, 2026](https://hdl.handle.net/11343/371614)) that may bear on the gaps. 6 extractions lacked full text. arXiv was partly rate limited. Retrieval was relevance-ranked and capped.
