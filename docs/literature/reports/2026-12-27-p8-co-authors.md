# P8: Relevant papers by our co-authors (automated review, 2026-12-27)

* **Prompt or search string:** P8
* **Tool and mode:** an automated search by an AI agent, using OpenAlex and the ORCID public record. DBLP refused automated requests
* **Run by:** an AI agent
* **Filters:** 18 named authors; no limit on dates
* **Results:** 1,222 records found and screened by title and abstract, except 7 that were skipped. 456 were relevant and 118 borderline. We kept 8
* **Link to the run:** not public

## Query as run

The tool turned the prompt into a protocol with six topics: information flow, verified systems, Isabelle, machine learning for proving, security of AI agents, and capabilities. The prompt:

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

## Summary

Two recent preprints by Brijesh Dongol are the most important finding. They define security for AI agents under prompt injection, with proofs in Isabelle/HOL. One proves that an agent is protected if the tools that an injection could call are taken away at the first untrusted read. That is close to what our monitor does when a domain is tainted. We did not know of either paper.

An older report by June Andronick and Gerwin Klein has the structure that search P7 recommends for the whole-system proof: untrusted components need no proof, and each trusted one has its own.

No paper found fills the gap in Joe-Heffer/agentic-seL4#155, which is confidentiality for the monitor and tool servers together.

## What this changes

1. **Compare `THM-09` with the fence theorem** before claiming that our result is new. The assumptions differ: ours allows any agent program and bounds leaks by what is released, and theirs assumes a limited form of injection and needs no release policy.
2. **Test the monitor as a fence.** Give outside content a label, leave that label out of the clearance of the tools that an injection could misuse, and add a scenario. This should need no change to the monitor.
3. **Keep the structure recommended in [search P7](2026-12-27-p7-automated-review.md).** The report by Andronick and Klein is a precedent for it, for invariants and not for confidentiality.
4. **Check l4v for the work by Daum and others** before stating by hand what the kernel guarantees to user programs.

None of these has been tried yet.

## Papers kept

| Paper | Why it matters | Notes |
| --- | --- | --- |
| Brijesh Dongol, 2026, On the Relative Security of Prompt Injection | Taking tools away at the first untrusted read, proved in Isabelle | [Notes](../papers/dongol2026-prompt-injection.md) |
| Brijesh Dongol, 2026, Relativising Integrity and Robustness | The same for what an agent does, and C code through AutoCorres2 | [Notes](../papers/dongol2026-relative-integrity.md) |
| June Andronick, 2012, Formal System Verification - Extension 2 | A whole-system proof in which only trusted components need their own | [Notes](../papers/andronick2012-system-framework.md) |
| Matthias Daum, 2014, Concerned with the unprivileged | seL4’s correctness theorem extended to user programs | [Notes](../papers/daum2014-user-programs.md) |
| Brijesh Dongol, 2022, Weak Progressive Forward Simulation | Which simulation proofs keep security properties | [Notes](../papers/dongol2022-forward-simulation.md) |
| Toby Murray, 2009, On Refinement-Closed Security Properties | Hostile components and open choices | [Notes](../papers/murray2009-refinement-closed.md) |
| Toby Murray, 2023, Assume but Verify | Proving that code releases only what it declares | [Notes](../papers/murray2023-assume-but-verify.md) |
| Dustin Bryant, 2026, Munkres’ General Topology Autoformalized | AI agents writing Isabelle proofs at scale | [Notes](../papers/bryant2026-munkres.md) |

[Murray 2013](../papers/murray2013-sel4-information-flow.md), [Murray 2016](../papers/murray2016-value-dependent-noninterference.md) and [Popescu 2021](../papers/popescu2021-bd-security.md) were found again, and already have notes.

Worth a look later:

* **Verified components on seL4:** [Automated Verification of RPC Stub Code](https://doi.org/10.1007/978-3-319-19249-9_18) (2015) and [Formally Verified System Initialisation](https://doi.org/10.1007/978-3-642-41202-8_6) (2013), for search P3 (#34).
* **Timing channels**, if they come into scope: [Proving the Absence of Microarchitectural Timing Channels](https://arxiv.org/abs/2310.17046) (2023).
* **AI agents for Isabelle:** [Just Type It in Isabelle!](https://arxiv.org/abs/2604.15713) (2026), and the setups in [Safe Agentic Workflows for Isabelle](https://doi.org/10.5281/zenodo.20108905) (2026).

## Gaps and follow-up

* **Checked:** the two 2026 preprints, the 2012 report and the 2022 paper, through a tool’s answers about their text. The other four were read as abstracts only. No proof was inspected, and we found no link to the proofs for the two preprints.
* **Author matching is uneven.** Five authors have no ORCID iD. For two of them, no publications could be matched. One profile mixes in the work of another person, which screening removed. An author with few results here may well have relevant work that the search missed.
* The tool summarised titles and abstracts only, and its “machine-checked” column says “not stated” for papers that are known to be machine-checked.
* 118 borderline records were not followed up.

## Tool output

Not copied here, because it is long (458 entries) and its summaries are unchecked. The table above and the links in the notes give the parts that we used.
