# P3: Which seL4 proofs hold when permissions change (automated review, 2026-12-27)

* **Prompt or search string:** P3
* **Tool and mode:** an automated review by an AI agent, which searched OpenAlex, Semantic Scholar, Crossref and arXiv
* **Run by:** an AI agent
* **Filters:** none
* **Results:** 3,108 records after duplicates were removed. 217 were screened by title and abstract, 49 were relevant, and details were taken from 28. We kept 4, besides those that already have notes
* **Link to the run:** not public

## Query as run

```text
Which formal proofs about seL4, or systems built on it, cover integrity, confidentiality or information flow, and which of them assume an access control policy that is fixed while the system runs? What work extends such proofs to capabilities granted or revoked at run time, or to user-level servers and component frameworks such as CAmkES and Microkit? State the assumptions, the kernel configuration and what was left unproved.
```

The search did not cover the seL4 proofs themselves. We read their sources at the versions this project pins, and most of the evaluation below rests on that.

## Summary

**While permissions change, we can rely on seL4 to do what its specification says for every kernel call.** That is functional correctness, and it holds whatever the capabilities are.

**seL4’s integrity theorem could cover untrusted domains between monitor requests, but the sandbox does not meet its conditions today.** The monitor holds `grant` on tool endpoints, and start-up leaves powerful capabilities behind. [Issue 46](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/46) proposes changes.

**seL4’s confidentiality theorem does not apply to this system**, and restarting it after each change would not help. Confidentiality has to come from our own proofs, `THM-09` and `THM-11`.

No paper found extends seL4’s kernel proofs to a policy that changes. The closest is a [2010 design](../papers/andronick2010-large-untrusted-components.md) in which a trusted component changes permissions at run time, proved for a model only.

## Which guarantees we can use

For AArch64 without MCS, in the verified configuration. l4v tests the first three on AArch64. A debug kernel has none of them, and x86-64 has only the first.

| Guarantee | While permissions change | For our system |
| --- | --- | --- |
| The C kernel does what the abstract specification says | Holds for every kernel call | **Can be used now**, for every domain and the monitor |
| Integrity and authority confinement: a call changes only what the policy allows, and authority stays within it ([Sewell 2011](../papers/sewell2011-sel4-integrity.md)) | Proved for one kernel call and any suitable policy, so the policy can be chosen again after each monitor request | **Not yet.** Two conditions fail, as described below. It can never cover the monitor’s own calls |
| Confidentiality ([Murray 2013](../papers/murray2013-sel4-information-flow.md)) | One policy for the whole run | **Cannot be used**, for the reasons below |
| The binary does what the C code says | Does not depend on the policy | **Not available.** l4v leaves this proof out on AArch64 |
| Start-up reaches the state in a capDL specification ([Boyton 2013](../papers/boyton2013-system-initialisation.md)) | Covers the start only | **Not available.** The proof runs on 32-bit Arm only, and does not cover the C loader |

### Why the confidentiality theorem does not apply

The conditions are in [`ADT_IF.thy`](https://github.com/seL4/l4v/blob/3f1683ca0e020a137c9c9ab3873eaecb0f8fa75f/proof/infoflow/ADT_IF.thy) and [`PasUpdates.thy`](https://github.com/seL4/l4v/blob/3f1683ca0e020a137c9c9ab3873eaecb0f8fa75f/proof/infoflow/PasUpdates.thy). Several fail, each for a reason that is part of our design:

* **No domain may control another.** The policy has to be well-formed for every label. The monitor controls all the others.
* **Each label has its own scheduler domain** on a fixed schedule. The sandbox runs everything in one.
* **The policy is the same for the whole run.** The theorem now holds from many starting states and not only one, but they all share the policy.
* **No interrupts other than the timer’s.** The network and clock drivers use them.
* **Calls go both ways.** A caller and a server that answers it can each affect the other, so the policy would let information flow in both directions.

### What the sandbox has to change

These two conditions of the integrity theorem fail. This comes from reading the Isabelle sources and our code, and has not been checked in Isabelle. **It limits what we can claim, and is not a known way to escape.**

1. **`grant` on an endpoint joins its users together.** `policy_wellformed` in [`Access.thy`](https://github.com/seL4/l4v/blob/3f1683ca0e020a137c9c9ab3873eaecb0f8fa75f/proof/access-control/Access.thy) says that whoever can receive on an endpoint must control everyone who holds `grant` on it. If a holder of `grant` can also receive, everyone who can `call` there must control it too. The monitor keeps endpoint capabilities with every right. The theorem therefore treats every tool server, and every client with `call`, as able to control the monitor. It then allows them nearly anything.
2. **Capabilities that nobody can reach still count.** After start-up the root task’s CNode stays, with full-rights endpoint capabilities and the `DomainCap`. The theorem’s condition `domain_sep_inv` allows no `DomainCap` anywhere. The capDL loader leaves its originals behind in the same way.

The monitor needs all rights for one kernel call, `CancelBadgedSends`. Our [kernel design proposals](../../proposals/kernel-design.md#8-draining-an-endpoint) found that call redundant while the holder is suspended, so `grant` can probably be given up. Interrupts are not an obstacle here, since the integrity theorem allows them.

### What to state as an assumption

* **The monitor’s kernel calls do what `platform.h` says.** This should be argued from the kernel’s specification and not from integrity.
* **Start-up code** sets up the capabilities as described. We test this against the kernel’s own list.
* **The compiler and the kernel’s assembly code** are correct on AArch64.
* **Devices with direct memory access** are absent or behave. The verified configuration leaves the SMMU off.
* **Timing** is not covered by any of these proofs.

## What should change in the proof plan

This combines the four searches of 2026-12-27: [P7](2026-12-27-p7-automated-review.md) on systems built from parts, [P5](2026-12-27-p5-automated-review.md) on refinement, [P8](2026-12-27-p8-co-authors.md) on work by co-authors, and this one.

| Change | From | Issue |
| --- | --- | --- |
| Prove one theorem about the whole system. Treat tool servers as arbitrary programs, with contracts only for `credential-store` and the sanitiser | P7, P8 | [47](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/47) |
| Split `outside_step` into agents, kernel, contained servers and trusted servers, and say what each rests on | P7, P3 | [47](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/47) |
| Do not cite seL4’s confidentiality theorem as support for `THM-09` or `THM-11` | P3 | [47](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/47) |
| Remove `grant` and start-up leftovers, so that the integrity theorem can cover untrusted domains, or argue without it | P3 | [46](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/46) |
| Say in `THM-11` that a failed request can carry a secret, and add what a domain sees | P5 | [48](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/48) |
| Compare `THM-09` with the 2026 preprints before calling it new | P8 | [49](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/49) |

The first change is already in progress for Joe-Heffer/agentic-seL4#155.

## Papers kept

| Paper | Why it matters | Notes |
| --- | --- | --- |
| Thomas Sewell, 2011, seL4 Enforces Integrity | The one seL4 security theorem that fits permissions that change | [Notes](../papers/sewell2011-sel4-integrity.md) |
| June Andronick, 2010, Towards Proving Security in the Presence of Large Untrusted Components | The closest system: a trusted component changes permissions at run time | [Notes](../papers/andronick2010-large-untrusted-components.md) |
| Andrew Boyton, 2013, Formally Verified System Initialisation | What is and is not proved about starting from capDL | [Notes](../papers/boyton2013-system-initialisation.md) |
| Mathieu Paturel, 2023, First Steps in Verifying the seL4 Core Platform | A method for proofs about servers | [Notes](../papers/paturel2023-core-platform.md) |

Papers that already had notes: [Murray 2013](../papers/murray2013-sel4-information-flow.md), [Murray 2012](../papers/murray2012-kernel-noninterference.md) and [Daum 2014](../papers/daum2014-user-programs.md).

Two older models, [Elkaduwe 2008](https://doi.org/10.1007/978-3-540-87873-5_11) and [Boyton 2009](https://doi.org/10.1016/j.entcs.2009.09.058), do cover creating, granting and revoking at run time. We did not keep them. They describe early versions of the kernel’s design and are not connected to its code, and l4v leaves the 2008 model out of its AArch64 tests.

## Limits of this search

* The tool read 20 papers in full, 5 as abstracts, and little more than the title of 3.
* It filtered records by terms before screening. That missed two relevant papers, which were added by hand, so there may be others.
* It found no security proof for seL4 on several cores or with MCS, and does not show that none exists.
* We have not read [Constable 2018](https://www.semanticscholar.org/paper/09e5e03e8585172d7945cba6e891ece929fce286), on integrity for Genode on seL4. Only its title was available.

## Tool output

This is an AI-generated summary. We checked only the claims used above. The links have not all been checked.

### Abstract

The kernel has machine-checked proofs of integrity and authority confinement ([Sewell et al., 2011](https://doi.org/10.1007/978-3-642-22863-6_24)) and of intransitive noninterference ([Murray et al., 2013](https://doi.org/10.1109/sp.2013.35)). Integrity lets capabilities change at run time, but only inside a policy that is fixed. Confidentiality is more restrictive: authority and channels between partitions are fixed after initialisation. Run-time grant and revocation are covered mainly by abstract capability models that are not connected to the C code. For CAmkES and the Microkit predecessor, the work read proves glue code, initialisation or library code for static architectures, and none of it proves an information-flow theorem for a whole system. I found no work that removes the fixed-policy assumption from the kernel's security theorems.

### Introduction

*Integrity* bounds what a subject can write, and *authority confinement* bounds how its authority can grow. *Confidentiality*, here stated as noninterference, bounds what a subject can learn. Two things can be "fixed" or "dynamic": the **capability state** (who holds what now) and the **policy** (the upper bound the proof is stated against). Most of the difference between the results below turns on that distinction.

### Methods

**Search.** OpenAlex, Semantic Scholar, Crossref and arXiv (arXiv in the first round only) on 2026-12-27, with no date limit and up to 50 hits per source per query. Six first-round queries and follow-up queries on dynamic policies, user-level frameworks and kernel configurations, plus citation snowballing from the two main kernel proofs; all are logged in `search_log.jsonl`. Europe PMC and NASA ADS were left out as off-domain. Duplicates were merged by DOI or title.

**Screening.** Included: work about seL4 or systems built on it that presents or surveys a formal model or proof bearing on integrity, confidentiality, information flow, isolation, access control, capability distribution, or user-level/framework verification. Excluded: passing mentions, engineering work without formal reasoning, and other kernels. Before screening, records were pre-filtered by seL4-related terms.

**Selection and extraction.** Included papers were ranked against each other by a model and the top 25 extracted, with two more added for coverage. Two central papers that the pre-filter missed were added by hand, one of which yielded no text. Of the 28 extracted records, 20 were read as full text (often author copies, some only in selected sections), 5 from the abstract and 3 from little more than the title.

| Stage | Records |
| --- | --- |
| Retrieved (all sources, before de-duplication) | 4104 |
| Unique after de-duplication | 3108 |
| Screened (after term pre-filter, plus 2 added by hand) | 217 |
| Included | 49 |
| Data extracted | 28 |

### Results

#### The proofs at a glance

| Result | Property | Policy | Level and configuration | Main gaps |
| --- | --- | --- | --- | --- |
| [Sewell et al., 2011](https://doi.org/10.1007/978-3-642-22863-6_24) | Integrity, authority confinement | Fixed per kernel call; capabilities change within it | Abstract spec, refined to C; ARMv6 API | No confidentiality; policy set-up not verified |
| [Murray et al., 2013](https://doi.org/10.1109/sp.2013.35) | Intransitive noninterference (nonleakage) | Inter-partition authority static after initialisation | C; ARMv6/v7, one core, static partition schedule | Timing channels, DMA, assembly, boot |
| [Sewell et al., 2013](https://doi.org/10.1145/2499370.2462183) | Carries the above to the binary | As above | ARM, gcc -O1 (most of -O2), one core | Assembly, hardware accesses, some functions |
| [Elkaduwe et al., 2008](https://doi.org/10.1007/978-3-540-87873-5_11) | Authority confinement | **Run-time create, grant, remove, revoke** | Abstract take-grant model | Refinement only sketched; no information flow |
| [Boyton, 2009](https://doi.org/10.1016/j.entcs.2009.09.058) | Confinement, no new information-flow paths | **Run-time operations, shared capability storage** | Abstract model | Refinement incomplete; not noninterference |
| [Boyton et al., 2013](https://doi.org/10.1007/978-3-642-41202-8_6) | Initialiser reaches the capDL specification | Static configurations | Initialiser model over capDL kernel model | C code, termination |
| [Fernandez, 2016](https://doi.org/10.26190/unsworks/18974) | CAmkES glue code, initialisation, policy refinement | Static by design | ARMv6 | Events, shared memory; no security theorem for a system |
| [Paturel et al., 2023](https://doi.org/10.1145/3609510.3609821) | Core Platform library correctness, mapping to CapDL | Static architecture | Library and tool output | No integrity or information-flow theorem |

#### Kernel integrity and authority confinement

The integrity theorem abstracts the kernel's capability state into a policy and proves that no kernel call writes, or gains authority, beyond what the policy allows; refinement carries this to the C code ([Sewell et al., 2011](https://doi.org/10.1007/978-3-642-22863-6_24)). Objects can still be created and deleted and capabilities propagated. A trusted subject may reconfigure the system, after which a new policy applies; the theorem does not span that change. Its assumptions include a well-formed policy (no Grant across labels, among other conditions), a state that already refines the policy, the system invariants, and that the current thread is the policy subject. Left open were confidentiality, verified policy set-up, coarse bounds, an IPC optimisation unusable across trust boundaries, and verification of trusted components. Hardware and compiler assumptions come from the underlying correctness proof.

That correctness proof was for ARMv6 on one i.MX31 core. It assumed the compiler, assembly, boot code, hardware and cache management, and left TLB and cache effects unmodelled ([Klein et al., 2009](https://doi.org/10.1145/1629575.1629596)).

#### Kernel confidentiality and information flow

A noninterference formulation suited to OS kernels, with domains that can depend on state, was developed first and applied partially to seL4 ([Murray et al., 2012](https://doi.org/10.1007/978-3-642-35308-6_12)). The completed proof covers the C implementation with seL4 configured as a separation kernel ([Murray et al., 2013](https://doi.org/10.1109/sp.2013.35)).

**Fixed policy: yes.** No capability may be transferred between partitions and channels that cross them cannot be destroyed. Within a partition, allocation, revocation and capability transfer remain allowed. It also assumes:

* correct compiler, linker, assembly, hardware and boot code;
* DMA disabled and only the timer interrupt enabled;
* a well-formed initial state consistent with the policy, with any cross-partition capabilities inert;
* a static round-robin partition schedule that is public;
* a deterministic user-level model, and no external-device communication between partitions.

Left out: timing channels, storage channels below the abstract specification, IOMMU-based DMA and delivering interrupts to partitions. A later journal account lists the same limits and adds that multicore and x86 were unverified ([Klein et al., 2014](https://doi.org/10.1145/2560537)). Binary-level translation validation extends the results below C for ARM ([Sewell et al., 2013](https://doi.org/10.1145/2499370.2462183); [Murray & Sewell, 2013](http://ssrg.nicta.com.au/publications/nictaabstracts/7076.pdf)). The composition is not a single end-to-end theorem ([Klein et al., 2014](https://doi.org/10.1145/2560537)).

A strengthened refinement with a model of individual user programs was built to make user-level noninterference provable, but does not itself prove it ([Daum et al., 2014](https://doi.org/10.1007/s00165-014-0296-9), abstract only).

#### Capabilities granted or revoked at run time

* The take-grant model of seL4 shows that authority between subsystems cannot increase under any sequence of create, grant, remove and revoke, provided they are not grant-connected at the start. Covert channels are excluded and information-flow analysis was future work ([Elkaduwe et al., 2008](https://doi.org/10.1007/978-3-540-87873-5_11)).
* Adding shared capability storage, [Boyton (2009)](https://doi.org/10.1016/j.entcs.2009.09.058) proves confinement and that no new information-flow paths appear, assuming the named entities persist and operations are atomic. Attempting the refinement exposed a flaw in an early operational specification (revocation during an interrupted grant), since fixed. The refinement was incomplete.
* The thesis version links this style of model to initialised systems and shows no new flow between "islands" over any command sequence ([Boyton, 2014](https://doi.org/10.26190/unsworks/18790)). It is not formally linked to the integrity or noninterference policies.
* A secure access controller whose trusted router deletes, recreates and grants capabilities at run time was analysed for explicit information flow, on a design model only. Refinement of the trusted code, agreement with seL4's operations and the initial distribution were left open ([Andronick et al., 2010](https://www.semanticscholar.org/paper/2c111708f53d3eecb1cdca9859f688e620f3cf70)). This is the closest work found on a concrete system that reconfigures itself.
* A capability-based information-flow model with dynamic policies is proved in Isabelle/HOL ([Sun et al., 2018](https://doi.org/10.1109/access.2018.2815766)). Only its abstract was read, which does not mention seL4; do not treat it as an seL4 result without reading it.

So "no new authority or flow paths between subsystems, whatever they do" exists for run-time operations at model level. A **policy that itself changes**, with a noninterference theorem for the kernel code, was not found.

#### User-level initialisation, CAmkES and Microkit

**Initialisation.** The verified initialiser algorithm establishes a capDL-specified capability distribution ([Boyton et al., 2013](https://doi.org/10.1007/978-3-642-41202-8_6)). It assumes a correct boot, accurate boot information, a well-formed specification and that it is the only thread making kernel calls. It excludes untyped, IRQ and ASID-pool capabilities, proves safety rather than success, and does not verify the C code. capDL itself is a description language with no security theorem ([Kuz et al., 2010](https://doi.org/10.1145/1851276.1851284)).

**CAmkES.** [Fernandez (2016)](https://doi.org/10.26190/unsworks/18974) generates per-system Isabelle proofs for one RPC connector, shows that the generated capDL specification matches the CAmkES generator's output, and proves that it refines a generated access control policy. The capability state is immutable at run time by design. It axiomatises system calls, trusts the C compiler, assumes single-threaded components and targets ARMv6. It does not cover events, dataports or shared memory, does not connect its formalisms to each other, and reports a case where contrived glue code could be proved correct wrongly. I found no instantiation of the integrity or noninterference theorems for a generated system in the parts read. An earlier report on CAmkES glue-code semantics ([Fernandez et al., 2013](https://www.semanticscholar.org/paper/a849ec847f312b45f49f789f19e6660d2951faa6)) could not be read. A MAC reference monitor for CAmkES reports modelling and a prototype but, in its abstract, no proof ([Goyal et al., 2021](https://doi.org/10.5220/0010462602370244)).

**Microkit / Core Platform.** [Paturel et al. (2023)](https://doi.org/10.1145/3609510.3609821) prove the main handler loop of the user library and validate the mapping from system description to CapDL per instance, excluding address-space contents. Global properties, the initialiser and a projection of kernel state remain unverified or assumed, and the architecture is fixed at configuration time. A calculus instantiated on Microkit proves capacity preservation, deadlock freedom and determinism, not security, with static mappings and no link to an implementation ([Liu & Potanin, 2026](https://doi.org/10.48550/arxiv.2611.40661), preprint).

**Other systems on seL4.** These mostly rely on kernel isolation rather than extend it. PARseL verifies a user-level signing process (single core, seL4 12.0.1, capabilities assigned at boot, boot components unverified) and argues attestation security informally ([Nunes et al., 2023](https://doi.org/10.48550/arxiv.2308.11921), preprint). A verified policy gate on CAmkES assumes isolation; its application policy can change at run time, but its deployed x86 QEMU configuration is not a verified one ([Iammongkol et al., 2026](https://doi.org/10.48550/arxiv.2609.12488), preprint). A layered attestation protocol has a formal analysis on an seL4 architecture ([Petz et al., 2021](https://doi.org/10.1145/3487212.3487340), abstract only). An extension of seL4 integrity to the Genode framework is directly on topic but only its title was obtained ([Constable, 2018](https://www.semanticscholar.org/paper/09e5e03e8585172d7945cba6e891ece929fce286)).

#### Timing channels

The information-flow proof has no notion of time. Proving time protection was first proposed, assuming hardware that can partition or flush all microarchitectural state ([Heiser et al., 2019](https://doi.org/10.1145/3317550.3321431); [Heiser et al., 2020](https://doi.org/10.1145/3421473.3421475), abstract only), and then formalised ([Sison et al., 2023](https://doi.org/10.1007/978-3-031-27481-7_8), title only). The most advanced result read is a conditional Isabelle theorem for single-core RV64 on a CVA-6 core with a flush instruction, with a static domain schedule and no channels between domains. Refinement proofs were not substantially repaired and integration with seL4's proofs was partial ([Buckley et al., 2023](https://doi.org/10.48550/arxiv.2310.17046), preprint).

#### Research outputs

Links reported by the papers, not checked: [Core Platform verification](https://trustworthy.systems/projects/TS/sel4cp/verification/), [PARseL](https://anonymous.4open.science/r/parsel-submission-1EC5/), [policy gate artifact](https://github.com/spanwich/http-gateway-artifact), [CoreFi](https://github.com/fiducia-lang/fidus).

### Discussion

**Summary of evidence.** The core kernel results are clear and consistent across primary papers. Whether an assumption is "fixed policy" depends on the property: integrity tolerates change within a fixed bound, confidentiality freezes everything that crosses partitions, and take-grant models handle arbitrary operations but stop short of the code. For frameworks, the verified pieces do not yet compose into a system-level security theorem in anything read here.

**Gaps.** Not found: kernel integrity or noninterference across a policy change; papers on security proofs for MCS, multicore, AArch64 or RISC-V integrity and information flow; an information-flow theorem for a CAmkES or Microkit system; verification of LionsOS or its driver framework for security. These are absences in this search, not proof that no such work exists. In particular, **the seL4 proof repository and documentation were not searched, and may cover architectures or configurations that no paper here reports.** Check the project's current proof status before quoting a configuration limit.

**Limitations of this review.** Screening, ranking and extraction were automated. The term pre-filter demonstrably missed relevant papers (two were added by hand), so others may be missing. 21 included papers were not extracted, among them further Core Platform verification reports and a HAMR component semantics. Eight extracted records rest on abstracts or titles. Full-text reading was sometimes partial, and author copies may differ from published versions. Verify quoted assumptions against the papers before relying on them.
