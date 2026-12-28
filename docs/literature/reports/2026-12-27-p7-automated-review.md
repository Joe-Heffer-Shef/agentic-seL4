# P7: Confidentiality for a system built from parts (automated review, 2026-12-27)

* **Prompt or search string:** P7
* **Tool and mode:** an automated review by an AI agent, which searched OpenAlex, Semantic Scholar, Crossref, arXiv, Europe PMC and ADS
* **Run by:** an AI agent
* **Filters:** none
* **Results:** the first search returned 1,081 hits before duplicates were removed, and a targeted search returned 280 records. 19 papers were kept, of which 17 were read, at least in part
* **Link to the run:** not public

## Query as run

P7, as the report restates it:

```text
How have machine-checked proofs established confidentiality (noninterference or information flow security) for a whole system composed of separate components, such as a trusted monitor or kernel, partly trusted servers and untrusted clients that communicate by message passing and shared memory? For each paper: the compositionality theorem, what is proved or assumed per component, how untrusted components are modelled, how asynchronous or delayed replies are handled, the proof assistant and the system.
```

The agent turned it into 27 searches, such as `compositional noninterference verification microkernel untrusted components` and `verified security monitor enclave noninterference untrusted operating system`.

## Summary

No paper found proves confidentiality for a system like ours, made of a monitor, partly trusted servers and untrusted clients. The work splits in two:

* **Proofs about a kernel or monitor** let the code around it be arbitrary, and need no proof about that code.
* **Composition theorems** join parts that were proved separately, and need a proof about every part.

An agent cannot be proved, so the second kind cannot cover the whole system. The first kind can, if tool servers are treated like agents wherever possible.

## Recommendation for the whole-system proof

This is for Joe-Heffer/agentic-seL4#155. It is our inference from the papers. No paper proves this design, and nothing here has been tried in Isabelle yet.

**Keep one proof about the whole system, and model each tool server as a domain that runs an arbitrary program. Write a separate contract only for the servers that have to be trusted.**

1. **Give servers their own steps.** Replace `SServe` and `SReply` with steps that a server’s domain takes: receive one request, write to a buffer, answer one held call. As for agents, a program decides which step to take from what the domain has observed. This adds the two behaviours that the model lacks, and pending calls stay in the state.
2. **Leave no choice open.** Which call is answered, and when, must come from the server’s program or the schedule. An open choice could be settled in the C code by looking at a secret, which is why the seL4 proof removed them ([Murray 2013](../papers/murray2013-sel4-information-flow.md)).
3. **Contain most servers by label alone.** A server whose clearance is within its label (the `tight` condition) receives nothing above its label. The same has to hold for the buffers it shares with clients. If everyone it can answer already carries that label, its replies tell nobody below it anything, whatever its code does. `file-store` and `code-exec` are meant to be outside the trusted code already, and this would prove it.
4. **Write contracts for the exceptions.** `credential-store` does not meet `tight`, and the sanitiser releases data on purpose. Each needs a short statement of what a reply and a buffer may depend on, to be proved about its C code. The main proof then uses only the contract.
5. **Split `outside_step` in `THM-11`** into agents, the kernel, contained servers and trusted servers, so that each assumption can be discharged or stated on its own.

### What has to be settled first

* **Callers must carry the server’s label.** `mint` taints whoever gets the right to call. Passing a `call` capability on does not, and `sys_ok` does not state the property. It has to become an invariant, probably for runs without passing, which is all that seL4 allows here. That may also replace the `sole_caller` assumption.
* **Clean-up relies on the server.** `drain` and `abort` work only if the server obeys. Decide whether the model lets a server that ignores them answer late. Labels should still contain such an answer, but the revocation theorems promise more than that.
* **The kernel stays an assumption.** seL4’s information flow theorem does not cover our calls: it assumes a policy that is fixed while the system runs, and it treats a synchronous call as a two-way channel. The proof should rest on what each kernel call does, as `platform.h` describes it.
* **Test before proving.** Add the server steps to the Python model and run `leak_search.py`, then Nitpick, before changing the proofs of `THM-08` to `THM-10`.

### Alternatives considered

| Approach | Why not |
| --- | --- |
| Join components with the composition theorem of [bounded-deducibility security](../papers/popescu2021-bd-security.md), as the search report suggests | Every communication has to be observable, and all secrets have to come from one component. A tainted agent can choose whether to call a tool by looking at a secret, so it fails the first condition by itself. The report names the second obstacle and misses the first |
| Prove each part against [assumptions and guarantees](../papers/murray2016-value-dependent-noninterference.md) | Every thread needs a proof, and agents cannot have one. The idea is kept for the contracts in step 4 |
| Keep the current events and change the tool servers to match them | A server would have to answer all its held calls together, and could not write to its buffers. The tools need both |

## Papers kept

| Paper | Why it matters | Notes |
| --- | --- | --- |
| Toby Murray, 2013, seL4: From General Purpose to a Proof of Information Flow Enforcement | Untrusted code as a function of what it observes, no open choices, and the limits of the kernel’s theorem | [Notes](../papers/murray2013-sel4-information-flow.md) |
| Andrei Popescu, 2021, Bounded-Deducibility Security | The composition theorem closest to our setting, and why it does not fit | [Notes](../papers/popescu2021-bd-security.md) |
| Toby Murray, 2016, Compositional Verification and Refinement of Concurrent Value-Dependent Noninterference | Contracts between components that share memory | [Notes](../papers/murray2016-value-dependent-noninterference.md) |
| Xupeng Li, 2022, Design and Verification of the Arm Confidential Compute Architecture | A monitor proof with arbitrary code around it and explicit releases | [Notes](../papers/li2022-arm-cca.md) |
| Xuheng Li, 2026, Machine-Checked Security and Correctness Verification of the pKVM Hypervisor | The same, with a theorem close in shape to `THM-09` | [Notes](../papers/li2026-pkvm.md) |
| Christoph Baumann, 2021, On Compositional Information Flow Aware Refinement | When refinement keeps confidentiality. For search P5 | [Notes](../papers/baumann2021-information-flow-refinement.md) |

The other papers in the tool output are background. They verify a kernel or hypervisor in the first way, or join proved components in the second.

## Gaps and follow-up

* **Checked:** the two theorems and the assumptions of Murray 2013, in the full text, and the conditions of the composition theorems of Popescu 2021 and Murray 2016, in their Isabelle sources. The recommendation rests on these.
* **Not checked:** the entry for pKVM, which could not be fetched. Baumann 2021 was read as an abstract only. Neither changes the recommendation.
* The search was ranked and capped, so it does not show that no such proof exists.
* Five of the 27 arXiv searches failed.
* Ask the authors of bounded-deducibility security whether they see a way round the condition on observable communication.

## Tool output

The report as the tool wrote it. It is unchecked unless stated above.

Date: 2026-12-27

### Question

How have machine-checked proofs established confidentiality (noninterference or information flow security) for a whole system composed of separate components, such as a trusted monitor or kernel, partly trusted servers and untrusted clients that communicate by message passing and shared memory? For each paper: the compositionality theorem, what is proved or assumed per component, how untrusted components are modelled, how asynchronous or delayed replies are handled, the proof assistant and the system.

### Answer

No paper found proves confidentiality for the whole combination. The work splits in two:

* Kernel and monitor proofs allow arbitrary untrusted code, but have no theorem for composing separately verified components.
* Composition theorems combine separately verified components, but require a proof about every one.

Searches were ranked and capped, so this is not proof that no such work exists.

### Composition theorems

#### CoSMeDis (S&P 2017) and BD Security (ITP 2021)

* Theorem: if A1 |= F1 and A2 |= F2, their synchronised product satisfies the composed policy (ITP Theorem 5; Theorem 7 is n-ary).
* Conditions: communication is compatible, strong and observable; secrets are polarized (one side originates them, the other gets them only by communication). The n-ary form allows one secret source in the network.
* Per component: prove BD security, usually by unwinding.
* Untrusted parties: observers only. No component runs arbitrary code.
* Communication and delay: synchronous matched send and receive; the framework says it can also express shared state. Asynchronous replies are not modelled.
* Tool and system: Isabelle/HOL; a distributed social network. API, session and file layers trusted.

#### Covern (EuroS&P 2018), after Murray et al. (CSF 2016)

* Theorem: if each thread has a strong low-bisimulation closed under its rely condition, keeps its guarantee, and all rely/guarantee pairs are compatible, the parallel program is timing-sensitive noninterferent (2018 Theorem 1). Theorem 2: typing every component in the logic suffices.
* Per component: verified in the logic; lock invariants and value-dependent classifications are the contracts.
* Untrusted parties: not accommodated.
* Communication and delay: shared memory and locks; RPC modelled with them. Delayed replies not addressed.
* Tool and system: Isabelle/HOL; a model of cross-domain input device software on seL4 (not the C code or kernel).
* Basis: Mantel, Sands and Sudbrock (CSF 2011), assume-guarantee theorem. That paper names no proof assistant.

#### SeLoC (Frumin, Krebbers, Birkedal)

Coq/Iris. Parallel composition rule with shared invariants; typed and manually proved modules link. Attacker observes low locations and can influence scheduling. No message passing; arbitrary unverified code not modelled; small libraries. Delayed replies not addressed.

#### VERONICA (CSF 2020)

Isabelle/HOL. Valid annotations plus per-thread typing give system security (Theorem 5.3.1), with declassification. Passive attacker, fixed public schedule, shared memory and I/O channels; every thread verified; example programs.

#### Zhao, Sanan, Zhang, Liu (arXiv 2309.09141)

Isabelle/HOL. Per-event rely-guarantee specifications plus step conditions give noninfluence and nonleakage (Theorem 4). Closed system; shared-variable multicore; abstract ARINC 653 kernel; no code refinement.

#### Sun et al. (CCS 2025)

Isabelle/HOL. Rely-guarantee decomposes a security-preserving refinement proof (Theorems 1-3). Shared memory and queuing channels; small ARINC 653 and auction models; no delayed replies, no unverified code.
Check: Definition 6(5) appears to conflict with the prose about which policy is stricter.

#### Zhao et al., channel-based communication (arXiv 1510.05091)

Isabelle/HOL. No compositionality theorem. Unwinding conditions per event on an abstract ARINC 653 specification, with a message transmitter domain; delivery is a separate event after the send. Atomic, single-core.

### Whole-kernel and monitor proofs

Untrusted code needs no proof in any of these.

#### seL4 (S&P 2013), Isabelle/HOL

* Theorem: nonleakage for the abstract specification, carried to C by refinement (Theorems 1-2).
* Assumed: compiler, assembly, hardware, boot code, correct initial configuration, DMA off.
* Untrusted code: all user code treated as malicious.
* Communication and delay: one-way shared memory and notifications; synchronous IPC forces two-way flow. Static schedule, uniprocessor. Delayed replies not addressed.

#### CertiKOS (PLDI 2016), Coq

* Theorem: security preserved across simulation from specification to C and assembly.
* Assumed: boot primitives, hardware model, user programs never have undefined behaviour.
* Untrusted code: arbitrary user processes.
* Communication and delay: IPC disabled, no preemption.

#### SeKVM (S&P 2021), Coq

* Theorem: noninterference per VM; no numbered top-level theorem.
* Assumed: boot, machine model, compiler; VMs do not leak voluntarily and encrypt I/O.
* Untrusted code: any host service and VMs.
* Communication and delay: page sharing and hypercalls; released values replaced by data oracles. Multiprocessor; delayed replies not addressed.

#### Arm CCA monitor (OSDI 2022), Coq

* Theorem: the specification simulates an ideal system with explicit declassification; noninterference rejected because the hypervisor can reclaim memory.
* Assumed: initialisation assembly and crypto library.
* Untrusted code: arbitrary hypervisor and Realms.
* Communication and delay: shared granules and hypercall registers; concurrent CPUs handled; delayed replies not addressed.

#### pKVM (preprint, 2026-12-21), Rocq

* Theorem: every real trace is an ideal-machine trace (Theorem 1). Two runs agreeing on host steps and declassified values give the host the same observations (Theorem 2).
* Assumed: boot, firmware, hardware, compiler and translation tools.
* Untrusted code: adversarial host and colluding VMs, including arbitrary requests and responses.
* Communication and delay: explicit memory sharing; non-atomic hypercalls with intermediate states visible to other CPUs.

#### Nickel (OSDI 2018), Z3 with Coq metatheory

Unwinding conditions plus data refinement for the NiStar and NiKOS kernels. Trusted daemons are trusted, not proved. No concurrency.

#### Komodo (SOSP 2017), Dafny (an SMT-based verifier, not a proof assistant)

* Theorem: noninterference of the monitor's SMC handler (Theorem 6.1; the paper proves a relaxation of it, Section 6.2), for both confidentiality and integrity. No component composition.
* Assumed: CPU, Dafny and Z3, the hardware specification and assembly printer, bootloader-provided isolated memory and secret.
* Untrusted code: an OS colluding with an enclave. Enclave execution is modelled by uninterpreted functions of its visible state and a nondeterminism seed.
* Communication and declassification: insecure memory is public; four declassification axioms (exception type, exit value, exit, dynamic page allocation).
* Delay and concurrency: single core; the OS may access insecure memory concurrently. Delayed replies not addressed in the parts read.

### For a design with all these parts

Inference, not shown in any paper: a new theorem would be needed joining a monitor proof (arbitrary clients, explicit declassification) to a component composition theorem (partly trusted servers). BD composition is a natural start for message passing, but its single-secret-source condition and synchronous communication are likely obstacles. Queues and pending replies would have to be modelled as state.

### Not read

* Dam et al. (CCS 2013), verified ARM separation kernel with inter-partition communication.
* Baumann et al. (CSF 2021), compositional information-flow refinement. Get this first.

### Reliability

Apart from Komodo, details come from agents reading pdftotext output, not checked line by line. Komodo comes from a keyword search and the security section, not a full read. Verify theorem statements against the PDFs before quoting them.

### Files

* `references.bib`, `included.jsonl`: the papers above
* `results.jsonl`, `results-targeted.jsonl`: all search hits; `search_log.jsonl`: log of the first search
* `papers/`: downloaded PDFs and extracted text (third-party copyright; do not commit)
