# Formal proving specification

The design of Strand 2 (formal proving work) as it currently stands. It accompanies [sandbox.md](sandbox.md), which specifies the runtime monitor, and maps directly to objectives `O6` to `O10`, challenges `C5` to `C8`, criteria `S6` to `S10`, and theorems `THM-01` to `THM-18` in [`project/plan.toml`](../../project/plan.toml). The research it draws on is listed in [related work](../related-work.md#formal-proving).

## Relationship to the reference model

The executable reference model in [`sandbox/model`](../../sandbox/model) specifies the monitor’s state and operations. The [Isabelle/HOL](https://isabelle.in.tum.de/) draft skeleton in [`proofs/theories/`](../../proofs/theories/) mirrors that structure:

* `Agentic_Model.thy` defines the abstract datatypes (`right`, `obj_kind`), state records (`cap`, `obj_state`, `pd_state`, `monitor_state`), and `admits`.
* `Agentic_Semantics.thy` defines the six operations, the actions of domains and tool servers, and set-up, as executable functions that mirror `monitor.py`.
* `Agentic_Invariants.thy` defines pure predicates matching invariants I2 to I6 and I9 from [sandbox.md](sandbox.md#invariants).
* `Agentic_Unwinding.thy` shows once, for any system, that if each step preserves an invariant and what an observer sees, so does a whole run. The step may release something to the observer, and then the two runs must release the same. `THM-12` uses it. `THM-09` follows the same argument in a proof of its own.
* `Agentic_Dynamic_Flow.thy` defines transitions over an abstract view of that state and proves non-interference while permissions change (`THM-12`).
* `Agentic_Preservation.thy` proves that I1 to I7 hold in every state the monitor can reach (`THM-01` to `THM-07`). It rests on `Agentic_Core_Invariant.thy` and `Agentic_Actions.thy`. See [Capability invariants](#capability-invariants-thm-01-to-thm-07).
* `Agentic_Selected.thy` proves that a badge which selects a buffer works only for a domain that has the buffer (I9, `THM-15`). See [Badges and buffers](#badges-and-buffers-thm-15).
* `Agentic_Flow_System.thy` states the same rules in the form that the confidentiality theorems need, and `Agentic_Flow_Bridge.thy` proves that every run of the semantics is a run of it. See [One authority, two views](#one-authority-two-views).
* `Agentic_Authority.thy` proves that what each domain holds follows from the supervisor’s requests alone, and not from any data (`authority_ignores_data`). The proofs about the C monitor use it. See [Whether a run fits](#whether-a-run-fits).
* `Agentic_Server_Code.thy` proves `THM-09` again for tool servers that remember everything they saw and sanitisers that count messages. See [Servers that remember, and sanitisers that count](#servers-that-remember-and-sanitisers-that-count).
* `Agentic_Limits.thy` says which requests [fit](#whether-a-run-fits) what seL4 and the C monitor can carry out. `THM-11` and the proofs about the C code share it.
* `Agentic_Flow_Cleanup.thy` proves that an observer learns nothing from the clean-up, including the cut-off of a domain that lost a buffer. The confidentiality theorems share it.
* `Agentic_Declassification.thy` proves that a domain above an observer can show it only what a sanitiser accepted (`THM-08`). See [Declassification](#declassification-o8).
* `Agentic_Confidentiality.thy` proves confidentiality for whole runs, up to what the sanitisers released (`THM-09`), and that revocation is not a covert channel (`THM-10`, `THM-13`, `THM-14`). See [End-to-end confidentiality](#end-to-end-confidentiality-thm-09) and [Revocation as a covert channel](#revocation-as-a-covert-channel-thm-10-thm-13-thm-14).
* `Agentic_Integrity_Policy.thy` is about seL4’s own integrity theorem, and stands apart from the others. It proves that a policy the theorem accepts exists if what the parties hold keeps three rules. See [sandbox.md](sandbox.md#conditions-of-sel4s-integrity-theorem). [`proofs/integrity/`](../../proofs/integrity/README.md) applies the theorem itself, and proves what seL4 makes of the monitor’s calls, that the monitor’s slots hold what they should if the system starts as described, which memory and capabilities the monitor’s calls leave alone, that a domain which the monitor suspends stays stopped until the monitor resumes it, and that the calls which give, narrow or take back a grant of a tool do what `THM-17` assumes. It also proves [what a domain can do between requests](../../proofs/integrity/README.md#what-a-domain-can-do-between-requests): which messages it can send and take, what it can read, and that only the supervisor can send requests to the monitor. An example shows that these conditions can hold for every kind of call that the monitor makes.
* `Agentic_Refinement.thy` says what an implementation has to show and what follows from it. [`proofs/refinement/`](../../proofs/refinement/README.md) applies it to the C monitor (`THM-11`, `THM-16`, `THM-17`). See [Refinement](#refinement-microkit-and-upstream-l4v-c6-c7).
* `Agentic_Kernel_View.thy` says what the kernel has to show after each platform call of the monitor. `THM-18` joins the proofs about the C monitor and about seL4 through it. See [The C monitor and the kernel together](#the-c-monitor-and-the-kernel-together-thm-18).
* [`proofs/calls/`](../../proofs/calls/README.md) proves which kernel calls the rest of the monitor’s C code makes, and that seL4’s library passes each of them on to the kernel unchanged. It also proves [contracts for the tool servers](../../proofs/calls/README.md#the-tool-servers) whose code the claims depend on. No registered theorem depends on it.
* `Agentic_Export.thy` exports `Agentic_Semantics.thy` as Standard ML, so that it can be run. See [Scenario cross-check](#scenario-cross-check).

```mermaid
flowchart LR
    HOL["Isabelle/HOL<br/>(Main)"] --> Model["Agentic_Model.thy"]
    Model --> Sem["Agentic_Semantics.thy"]
    Sem --> Exp["Agentic_Export.thy<br/>(scenario cross-check)"]
    Sem --> Pres["Agentic_Preservation.thy<br/>(THM-01 to THM-07)"]
    Inv --> Pres
    Pres --> Sel["Agentic_Selected.thy<br/>(THM-15 &amp; witness)"]
    Sel --> Audit
    Pres --> Bridge["Agentic_Flow_View.thy,<br/>Agentic_Flow_Bridge.thy<br/>(every run of the semantics<br/>is a run of the flow system)"]
    Dyn --> Flow["Agentic_Flow_System.thy"]
    Flow --> Bridge
    Flow --> Clean["Agentic_Flow_Cleanup.thy"]
    Flow --> Auth["Agentic_Authority.thy<br/>(what is held does not<br/>depend on data)"]
    Auth --> Lim["Agentic_Limits.thy<br/>(which requests fit)"]
    Bridge --> Lim
    Lim --> Refine
    Clean --> Decl["Agentic_Declassification.thy<br/>(THM-08 &amp; witness)"]
    Decl --> Conf["Agentic_Confidentiality.thy<br/>(THM-09, THM-10, THM-13,<br/>THM-14 &amp; witnesses)"]
    Conf --> Audit
    Conf --> Server["Agentic_Server_Code.thy<br/>(servers that remember,<br/>sanitisers that count)"]
    Auth --> Server
    Server --> Audit
    Conf --> Refine
    Bridge --> Refine["Agentic_Refinement.thy<br/>(what an implementation must show)"]
    Lim --> CStep["proofs/refinement/<br/>(core.c matches the model)"]
    CStep --> C11["proofs/refinement/<br/>(THM-11, THM-16, THM-17<br/>and THM-18 for the C monitor)"]
    Refine --> C11
    Pres --> Audit
    Model --> Inv["Agentic_Invariants.thy<br/>(I2–I6, I9)"]
    HOL --> Unw["Agentic_Unwinding.thy"]
    HOL --> Pol["Agentic_Integrity_Policy.thy<br/>(conditions of seL4's<br/>integrity theorem)"]
    Unw --> Dyn
    Inv --> Dyn["Agentic_Dynamic_Flow.thy<br/>(THM-12 &amp; witness)"]
    Dyn --> Audit["proofs/audit.py<br/>+ proofs/provenance/"]
    AFP["AFP:<br/>Bounded_Deducibility_Security"] --> BD["proofs/afp/<br/>(run bound of THM-08)"]
    Decl --> BD
    L4V["seL4 l4v<br/>(post-split)"] --> Int["proofs/integrity/<br/>(seL4's integrity theorem)"]
    Pol --> Int
    Calls["proofs/calls/<br/>(the monitor's kernel calls<br/>are on a list)"] -- "the list" --> Int
    L4V -. "planned: C7" .-> Refine
```

The `Agentic_seL4` session is checked by `Isabelle2025-2` in continuous integration (`.github/workflows/isabelle.yml`, via `make check-proofs`) with `quick_and_dirty=false`, and statically audited by `proofs/audit.py`.

While a proof is being developed, `python3 -m proofs.prover check` gives a quick answer about one snippet from a long-running Isabelle server, including the goals that remain, and applies the same token audit. `python3 -m proofs.prover watch` does the same for a theory whose imports build, and keeps those in saved heaps. The session build is still what decides whether a theorem is proved, because a server session accepts `sorry` and checks only the snippet and its imports.

## Scenario cross-check

A proof about `Agentic_Semantics.thy` says something about the monitor only if the semantics describe the monitor that was designed. The semantics and `monitor.py` are written separately, so `make crosscheck-proofs` exports the semantics as Standard ML, runs both, and compares them. It is a test and not a proof: it covers only the steps that it runs. CI runs it when the theories, the cross-check files, the reference model or anything in `evaluation/` changes.

The comparison runs three sets of scenarios:

* every scenario in [`evaluation/scenarios/`](../../evaluation/scenarios/)
* hand-written edge cases in [`proofs/crosscheck_cases/`](../../proofs/crosscheck_cases/), for rules that the others rarely reach
* 100 generated runs of 30 random steps (`proofs/crosscheck_generate.py`), the same ones each time

After set-up and after every step, it compares:

* whether the step was allowed, and what it returned
* each domain’s taint and the number of capabilities issued to it
* each capability’s holder, slot, object, rights, issued rights, badge and parent
* each object’s label, clearance, contents, mapped domains, used badges, queue, calls in flight and received data

It also compares the final leaks. Any difference fails the check, and so does a scenario that is missing, repeated, damaged or cannot be translated (non-ASCII text or an unknown sanitiser `block_patterns` entry).

A comparison that never fails shows nothing. [`crosscheck_planted.toml`](../../proofs/crosscheck_planted.toml) therefore lists deliberate errors in the semantics, such as a `mint` that does not taint the holder. The check runs a copy of the semantics with each error, and fails if a copy still agrees with the reference model.

The comparison does not cover:

* **Suspension.** Both sides suspend a domain only while an operation runs, so `running` is true after every step and that check cannot fail.
* **Requests to narrow or revoke the monitor’s originals.** Both sides refuse them, but a scenario cannot name an original. Unit tests check `monitor.py`.
* **The code generator, Poly/ML and the driver**, which are trusted here. No proof depends on them.
* **The seL4 implementation.** `make test` compares the C core with `monitor.py` separately.

## Searching for leaks

[`leak_search.py`](../../sandbox/model/leak_search.py) tests confidentiality on the reference model before anyone tries to prove it. It compares pairs of random runs. The two systems differ only in the contents that an observer may not see, the supervisor’s requests are the same, and each domain chooses its actions from what it can see. If the observer’s views ever differ, that is a leak. Every clearance is within its object’s label (the [`tight` condition](#configuration-condition)). Tool servers are treated like domains: a server decides from all that its tool has seen whether to take in its queue, answer one of the calls that it holds, or write to one of its buffers. It writes only to a buffer whose label covers the tool’s own, which the search takes as given. A pair ends when the sanitiser releases different messages, because the observer may then tell the runs apart.

No leak is known. The search includes calls whose capability [another domain also holds](#shared-call-capabilities).

Finding nothing proves nothing: a leak that needs a rare sequence can be missed. Two choices make the search more sensitive. Most pairs start with a shared call and with a domain that knows a secret, because purely random runs rarely get there. The unit tests plant three leaks in the model and check that all are found. One of them is a `mint` that does not taint.

## Proof skeleton

[`proofs/theories/skeleton/`](../../proofs/theories/skeleton/) holds theorems that are stated before they are proved. They are derived from smaller lemmas, and the lemmas may still be `sorry`. It is empty at present. This shows early whether the lemmas are enough to give the theorems, and lets each lemma be proved separately.

The skeleton is its own session, `Agentic_seL4_Skeleton`, because `sorry` makes Isabelle accept any statement. `Agentic_seL4` cannot import it, `proofs/audit.py` rejects a theorem marked `proved` while it is there, and metric V2 counts what is missing. A file moves to `proofs/theories/` when it and everything it imports are free of `sorry`.

The skeleton covers the proofs only. The other success criteria (a running system, red-team results, usability and adoption) are measured, not proved. Nor do the theorems cover timing channels, the sanitiser’s choice of what to accept, or a supervisor whose requests depend on secret data.

### One authority, two views

The reference model decides what the monitor does. `Agentic_Semantics.thy` mirrors it, and `THM-01` to `THM-07` are about those semantics. `THM-08` to `THM-10`, `THM-13` and `THM-14` compare two systems, which is easier in a different form, so they use `Agentic_Flow_System.thy`. There, domains are programs, each domain numbers its own capabilities, and what a domain has observed is recorded.

`Agentic_Flow_System.thy` is not a second design. `Agentic_Flow_Bridge.thy` proves `rrun_see`: map a state of the semantics to the flow system, and any run of the semantics becomes the run of the flow system with the same events. The proof has no `sorry`. A theorem about the flow system therefore holds of the semantics, and an implementation has to match the semantics only.

Both follow the reference model on these points:

| Point | Behaviour |
| --- | --- |
| Wiping a buffer | Automatic when the client loses it, or at the next grant if the client’s taint is above the buffer’s label |
| Clients of a buffer | One besides the server. A grant takes the buffer from the client before |
| Losing a buffer | Ends `write` and `call` on every endpoint of its server that the domain holds. This is a second stage after every step: `leave_servers` in the semantics and `leave` in the flow system. `lost_buffer_ends_access` proves that it works |
| Clean-up of queues and calls | By badge, so a copy held elsewhere keeps a message or call alive |
| Badges | Used up when first requested, even if the request fails |

The bridge starts from a booted state in which no badge has been used (`unused_badges`). It covers the supervisor’s requests, and one action at a time from each domain and each tool server. The semantics always refuse an action by a suspended domain, and no state between two events has one.

### Shared call capabilities

Clean-up goes by badge, so when two domains hold a capability with the same badge, one of them can decide whether the other’s call survives. Suppose a domain q passes a `call` capability on tool x to p, and p has a call in flight on x. The supervisor revokes p’s capability. If q still holds its own, p’s call survives, and if not, it is aborted. An observer who sees p learns which, and so learns whatever made q keep or lose its copy.

This is harmless if the observer sees q as well, and `callers_ok` makes sure of that: a domain within the observer’s label can call, and wait for, only tools within that label. In a [`tight` configuration](#configuration-condition), whoever else can call such a tool is then within the label too.

Every run from boot keeps `callers_ok` (`callers_boot` and `callers_ok_step`), because `mint` [taints the holder](sandbox.md#hiding-a-taint-from-less-tainted-domains) with the tool’s label, and a capability can be passed on only to a domain with at least the sender’s taint. Nothing has to be assumed about who shares a capability. `needed_callers_ok` in `Agentic_Checks.thy` proves that `THM-08` is false in states without it, and there are counterexamples for the other theorems.

The reference model had this leak while a call, and not `mint`, was what tainted the caller. `SharedCalls` in [`test_monitor.py`](../../sandbox/model/tests/test_monitor.py) runs an example under both rules.

## Capability invariants (`THM-01` to `THM-07`)

A state is `reachable` if it follows from registering objects and then taking any sequence of the actions in `Agentic_Semantics.thy`, by any domain. `THM-01` to `THM-05` say that I1 to I5 hold in every such state. `THM-06` says that no run lowers a taint, and `THM-07` that every step cleans up after the rights it takes away. The actions of a tool server are among them: it can take in its queue, answer one held call or all of them, and write anything to its own buffers.

I1 to I5 are not inductive on their own, so the proof carries a stronger invariant, `core_inv`, through every action. It adds:

* well-formedness (`wf_state`)
* a domain other than the server that has a buffer mapped holds `read` or `write` on it (`inv_buffer_mapped`)
* a domain that holds `read` or `write` on a buffer has it mapped (`inv_holder_mapped`)
* a buffer has at most one client besides its server (`inv_single_client`)

The second mapping rule is needed for `THM-07`. Suppose an untainted domain held `read` on a buffer without having it mapped, and a tainted client had it mapped through a copy of that capability. A `revoke` of the first capability cleans up for the untainted domain while the client is still mapped, so it does not wipe. It then cleans up for the client, whose taint makes the wipe wait. The buffer keeps its contents although an untainted domain has lost it, which `cleaned` forbids. No reachable state is like this.

`THM-07` covers every right lost in a step, whether through `revoke`, `narrow`, a change of client or a rise in taint. It has two parts:

* The clean-up is complete for each capability that existed before the step (`cleaned`). A buffer is unmapped and wiped, and messages and calls that relied on the lost right are gone. If the client’s taint is above the buffer’s label, the wipe waits for the next grant.
* After a `revoke`, the capability named and everything derived from it no longer exist (`revoked`).

### Badges and buffers (`THM-15`)

`selected_buffers_held` proves I9 for every reachable state: a domain with `write` or `call` on an endpoint has every buffer mapped that the endpoint’s server uses for its badge. It follows from two facts.

* **A new use of a badge was checked.** Only `mint`, `declassify` and `transfer` can give a domain a badge that it could not use before, and each checks `has_selected` in the state before the step (`raw_uses`).
* **A lost buffer ends the old uses.** A domain that loses a buffer is cut off from its server in the same step (`leave_servers`).

The proof assumes that the ranges in the model (`o_selected_by`) are the ones that the tools use. The loader sets them from the constants that the tools read (`tool.h`). No proof covers that step.

### Limits of these theorems

* **They are about `Agentic_Semantics.thy`.** The [cross-check](#scenario-cross-check) tests that it agrees with `monitor.py`, and [`THM-11`](#refinement-microkit-and-upstream-l4v-c6-c7) connects it to the C monitor.
* **A tool’s reply is a fixed function** (`o_answer`) of what the tool held at boot and everything it has received. It may repeat all of it, which is the worst case for a tool server. A tool that takes in data from outside the system during a run is not covered. The scenario cross-check uses only tools that always give the same reply. The leak search also uses ones that repeat everything.
* **Each action is one step.** The states inside an operation, where a domain is suspended, are not modelled.
* **They say nothing about what a domain can infer** from a clean-up. That is [`THM-10`, `THM-13` and `THM-14`](#revocation-as-a-covert-channel-thm-10-thm-13-thm-14).

## Dynamic policy model (C5)

The 2013 seL4 information-flow proof and its RISC-V and AArch64 successors assume a static communication topology and a static partition schedule. Granting, narrowing or revoking cross-domain capabilities—and moving an agent monotonically from an untainted to a tainted state—breaks the static policy relation preserved by authority confinement.

To model dynamic policies without abandoning information-flow guarantees:

* Policy state (each domain’s taint label and each object’s current label and clearance) is part of the system state, not a fixed parameter.
* Flow admissibility (invariant I5, `THM-05`) ties current capabilities to the current dynamic policy: raising a domain’s taint triggers cut-off revocation before the transition completes.
* Taint monotonicity (invariant I6, `THM-06`) ensures domains cannot regain lowered labels after observing confidential data.
* Revocation non-interference (`THM-10`, `THM-13`, `THM-14`) shows that revocation and its clean-up do not themselves introduce a covert channel across domains (for example, by exposing whether a victim held a capability or queued message). See [Revocation as a covert channel](#revocation-as-a-covert-channel-thm-10-thm-13-thm-14).

## Permissions that change after boot (`THM-12`)

`Agentic_Dynamic_Flow.thy` proves `dynamic_permission_noninterference`. An observer at level L sees every domain whose taint is within L (its rights, taint and observations) and the contents of every object whose label is within L. If two systems look the same to that observer, they still look the same after any sequence of supervisor requests and domain actions. The corollary `boot_secrets_stay_hidden` starts from a booted system in which no domain holds any rights, so every permission in the run is granted after boot.

The model works as follows:

* **State**: the rights each domain holds on each object, taints, object labels, object contents and each domain’s observations all change at run time. Only clearances are fixed.
* **Requests**: grant (covering `mint`), narrow, revoke, taint and wipe, in any order. Raising a taint removes `write` and `call` wherever the new taint is not admitted.
* **Domains**: each is an arbitrary function from what it can see to its next action, so a compromised agent is included. Actions check only that a right is held. The cut-off of rights when a taint rises is what makes this safe.
* **Link to the capability model**: `flow_view_invariant` shows that the abstract invariant is equivalent to `inv_flow_admissible` (I5) on a `monitor_state`.

### Configuration condition

The theorem assumes `tight`: every object has a clearance, and that clearance is within the object’s own label. No write can then raise a label. The condition concerns the boot configuration, and needs no run-time check.

The condition cannot simply be dropped. `label_upgrade_leaks` proves that with an unlabelled buffer that admits every label, a tainted agent can choose whether to write to the buffer. The write raises the buffer’s label, the next reader is tainted and loses its network access, and the external service learns one bit from whether that reader’s message arrives. The Python reference model prevents this by refusing a write to a buffer or store unless the writer’s taint is within the object’s label (scenario EXF-006). It applies the rule to memory only, so its tool endpoints inside the system can still admit labels they do not carry.

### Limits

* **Passing capabilities on** follows the same rule as `transfer` in the reference model, but moves rights between domains without a derivation tree.
* **The schedule and the supervisor’s requests are the same in both runs.** A supervisor that reacts to secret data, and timing channels, are not covered.
* **Revocation acts on one domain and object at a time.** The cascade through the derivation tree, message queues, in-flight calls, suspension and automatic buffer wiping are left to `THM-07`, `THM-10`, `THM-13` and `THM-14`.
* **Sanitiser routes** (`declassify`) are left to `THM-08` and `THM-09`.
* **It is not connected to the C monitor.** [`THM-11`](#refinement-microkit-and-upstream-l4v-c6-c7) is about the semantics instead.

## Declassification (O8)

Strict non-interference forbids any flow from labelled data to external services, which prevents useful tasks such as reporting redacted summaries (scenario BEN-002). Declassification is therefore modelled explicitly as release through a trusted sanitiser (`THM-08`), drawing on declassification theory and [bounded-deducibility security](https://isa-afp.org/entries/Bounded_Deducibility_Security.html) from the [Archive of Formal Proofs](https://www.isa-afp.org/):

* The sanitiser is the only outbound route permitted to a tainted domain (invariant I8).
* The formal bound specifies what an external observer may deduce across allowed sanitiser outputs, keeping the sanitiser’s application-layer filtering assumptions explicit (challenge C4 in [objectives.md](../project/objectives.md)).

`THM-08` is proved in `Agentic_Declassification.thy`. It is about one step of a domain whose taint is above the observer’s label. If the observer sees any change, the domain sent a message through a sanitiser whose filter accepted it, and the change is the arrival of that message and nothing else. It assumes:

* the invariant of the flow system (`sys_ok`), which every run from boot keeps
* `callers_ok`, for the reason given in [Shared call capabilities](#shared-call-capabilities), which every run from boot also keeps
* a configuration in which no object other than a sanitiser accepts data above its own label, and in which a server’s buffers [carry at least the labels of its tools](#tool-servers) (`tight_config`)

`Agentic_Checks.thy` has a counterexample for each assumption. The theorem does not say that the filter is wise, only that nothing gets past it. `high_run_bounded` extends the bound to a run in which only domains and tools above the observer act: two starting states that look the same to the observer and give the same releases give the same observations throughout. Runs that also contain supervisor requests or actions by other domains are left to `THM-09`. The proof is direct and does not use the AFP.

### The run bound as bounded-deducibility security

`any_run_bd_secure` in [`proofs/afp/`](../../proofs/afp/README.md) derives from `dynamic_confidentiality` ([`THM-09`](#end-to-end-confidentiality-thm-09)) that the system satisfies the AFP’s definition of bounded-deducibility security. It covers every run that `THM-09` covers, with supervisor requests and actions by any domain or tool. A trace is a starting state and a schedule, which includes the tool servers’ programs. The definition has four parameters, and the result means only as much as these choices, which a person has to review:

| Parameter | Choice |
| --- | --- |
| Secret | The starting state, the schedule, and what the sanitisers released to the observer |
| Observation | The schedule, and what the observer sees after each event |
| Bound | The starting state could be any other that satisfies `sys_ok`, looks the same to the observer and leads to the same releases |
| Trigger | Always true, so no run is left out |

This shows that our bound is a case of a published definition. It does not strengthen the guarantee, and the [limits of `THM-09`](#limits-of-the-confidentiality-theorem) stay. In particular, the supervisor’s requests are part of the schedule, which the observer sees and which is the same for both secrets. The starting states satisfy the invariants `sys_ok` and `callers_ok`, and the configuration is `tight`.

`THM-09` compares the ends of two runs, and the observation here has every state on the way. `run_bounded` closes that gap by applying `THM-09` to each prefix of the run.

`any_run_bd_secure_nonvacuous` has a run from boot in which the supervisor makes requests, a domain acts while the observer can see it, and the observer sees a release. The bound relates two different secrets for it.

**The narrower result.** `sanitiser_bd_secure` has the same parameters except for the trigger, which allows only runs in which domains and tools above the observer act. These are the runs that `high_run_bounded` covers. It is now a corollary of `any_run_bd_secure` and says nothing more. It is kept, with its own witness, only to show how the bound of `THM-08` relates to that of `THM-09`. A person reviewing the parameters needs to review the wider result alone.

## Importing from the Archive of Formal Proofs

No theory in `proofs/theories/` imports from the [Archive of Formal Proofs](https://www.isa-afp.org/) (AFP). The [audit](#keeping-ml-out-of-theories) rejects any import other than a project file, `Main` or `Complex_Main`, and any session built on one other than `HOL` or `Pure`.

AFP proofs are machine-checked, the entries are [refereed](https://www.isa-afp.org/about/), and they are maintained against the current Isabelle release. That supports their validity as proofs. It does not show that their definitions mean what this project needs, and the [submission guidelines](https://www.isa-afp.org/submission/) do not forbid axioms. The policy is therefore to allow named, pinned entries one at a time, and never the archive as a whole. An entry is allowed only when all of these hold:

* A person approves the entry by name.
* Its archive, and that of every AFP entry it imports, is pinned by release and SHA-256.
* Those entries are reviewed for axioms, oracles (including `by eval`), ML, and the commands and proof methods they define.
* The audit and the `ROOT` rules allow that session and no other.
* Imported definitions that a proved theorem depends on are covered by the [statement snapshot](#keeping-statements-and-definitions-fixed) or reviewed by a person.
* Each of those entries is cited in [`references.bib`](../references.bib) in the [form the AFP asks for](https://isa-afp.org/help#citing-entries): authors, title, *Archive of Formal Proofs*, month and year, entry address and “Formal proof development”.

The checks do not cope with an import in general:

* [`ml_guard.py`](../../proofs/ml_guard.py) rejects listed commands and methods. It knows those of AutoCorres2, but a command or ML-taking method that another entry defines would pass.
* The statement snapshot follows project definitions only.
* The oracle check does not report axioms.
* The `WITH_AFP=1` option of [`proofs/docker/Dockerfile`](../../proofs/docker/Dockerfile) downloads the whole archive without a checksum.

Premise search downloads and reads AFP sources without running them, and this policy does not restrict it.

### Bounded-Deducibility Security

[`proofs/afp/`](../../proofs/afp/README.md) imports one theory, `Abstract_BD_Security`, from [Bounded-Deducibility Security](https://isa-afp.org/entries/Bounded_Deducibility_Security.html) by Popescu, Lammich and Bauereiss. The entry was approved by name on 27 December 2026, for that session only. No registered theorem depends on it. How it meets the conditions above:

* **Pinned.** The release is pinned by SHA-256, and so is the theory itself ([`reviewed.sha256`](../../proofs/afp/reviewed.sha256)). The build gives Isabelle no other file of the entry.
* **Reviewed.** The theory has 49 lines and imports only `Main`. It has one locale, one definition and one lemma. It has no axiom, oracle or ML, and defines no command or proof method. `BD_Security_TS` and the rest of the entry are neither used nor reviewed.
* **Audited.** [`library_imports.py`](../../proofs/library_imports.py) fixes the session, its imports and its files. The checks on `sorry`, axioms and ML cover the project’s own theory in it.
* **Not covered.** The statement snapshot does not include this session, so a person has to review the instances. [What it says](#the-run-bound-as-bounded-deducibility-security) is described with `THM-08`.

### seL4’s integrity proofs

[`proofs/integrity/`](../../proofs/integrity/README.md) imports l4v’s `Access` session, which holds seL4’s integrity theorem. l4v is not in the AFP, and is much larger than an AFP entry: `Access` rests on seL4’s abstract specification and on the proofs of the kernel’s invariants. Joe Heffer approved the import on 27 December 2026, for this session only and at the pinned commit. A new commit, or use in another session, needs a new approval. How it meets the conditions above:

* **Pinned.** The build clones l4v and seL4 at the pinned commits, so Git checks every file against them. Two steps then change files in a copy: l4v’s own scripts generate part of the specification from the kernel’s source, and the PDF documents are turned off.
* **Axioms.** Besides definitions, what the session loads assumes one axiom: interrupt numbers from the hardware are at most the highest that the kernel configuration allows (`irq_oracle_max_irq`). l4v also leaves many hardware operations undefined, and assumes nothing about them.
* **Oracles.** Isabelle’s `Thm_Deps.all_oracles` reports one for the theorems in the README: `holds_by_evaluation`. l4v proves some facts by running generated code, so the code generator is trusted here. It does not report `skip_proof`. This was checked by hand on 29 December 2026, and the axioms on 27 December 2026.
* **Audited.** [`library_imports.py`](../../proofs/library_imports.py) fixes the session, its imports and its files. The checks on `sorry`, axioms and ML cover the project’s own theories in it.
* **Not reviewed.** Nobody here has read l4v’s proofs, its ML, or the commands and proof methods that it defines. The trust in them rests on seL4’s own review and on Isabelle checking the proofs.
* **Not covered.** The statement snapshot does not include this session, so a person has to review what the theorems say. CI builds it only at night, in the [recheck with a patched kernel](#soundness-bugs-in-isabelle2025-2), so an error in a pull request shows after the merge.

### What is assumed about memory and repeated calls

[Separate proofs](../../proofs/integrity/README.md#mapping-unmapping-and-wiping-memory) show that the kernel gives and takes away access to memory as `THM-17` assumes. Isabelle cannot settle these points, so they are assumed:

* **TLB.** l4v’s abstract specification has no TLB. It says that the kernel clears the entries for an address after it changes a mapping, but not what that does. We assume that no domain then uses an old entry.
* **Caches.** The specification has no caches either. We assume that all mappings of a page, the monitor’s included, see the same bytes. They are all cacheable, and Arm’s architecture keeps such mappings coherent.
* **The monitor’s own view of a page.** The C proof shows that the monitor writes zero to every byte at the address that the loader gave it. That this address leads to the page in question is assumed.
* **Repeated calls.** A suspended domain makes its waiting call again, [which is proved](../../proofs/integrity/README.md#a-call-that-is-made-again). The model leaves this out. We assume that each server carries a request out once, by its [request number](sandbox.md#calls-that-are-repeated). This is tested.
* **Outcomes.** The theorems are about every result that the specification allows. They do not show that a call has one.

### The C refinement proofs

The [C refinement proofs](#refinement-microkit-and-upstream-l4v-c6-c7) import [AutoCorres2](https://isa-afp.org/entries/AutoCorres2.html), [Simpl](https://isa-afp.org/entries/Simpl.html) and [Word_Lib](https://isa-afp.org/entries/Word_Lib.html). Joe Heffer approved these three entries on 26 December 2026, for the sessions in `proofs/refinement/` only and at the release pinned in [`proofs/docker/Dockerfile`](../../proofs/docker/Dockerfile). A new release, or use in another session, needs a new approval. Joe Heffer approved their use in [`proofs/calls/`](../../proofs/calls/README.md) on 28 December 2026, at the same release. The approval accepts that part of the review below is not done. The other conditions above still apply: `THM-11` cannot be marked `proved` until the audit and the statement snapshot cover these sessions. The archive is pinned by release and SHA-256. The review so far:

* **Axioms**: AutoCorres2 has axioms about inline assembly, and `core.c` has none. Simpl declares one constant without defining it, `NoBody`, and assumes nothing about it.
* **Oracles**: Isabelle’s `Thm_Deps.all_oracles` reports none for the 362 theorems in the six theories in `proof/`, checked by hand on 26 December 2026. It reports `skip_proof` for two equations that Isabelle’s Quickcheck generates for C structures (`full_exhaustive_agentic_cap_C` and `full_exhaustive_agentic_reply_C`), which none of those theorems depends on. CI does not repeat this check. AutoCorres2 can skip proofs in ML when `skip_umm_proofs` or `quick_and_dirty` is set, and the build sets neither. Two functions (`export_prop` in `utils.ML` and `strip_all_fix` in `Polish.thy`) skip a proof whatever the settings. Each keeps only the proposition of the result and discards the theorem. `Apply_Trace.thy` also declares an oracle, `count_cheat`, for its tracing command. A proof that relied on any of these would show in `all_oracles`.
* **Not reviewed**: the rest of the ML in these entries, and the commands and proof methods that they define. The entries hold about 120 ML files, nearly all in AutoCorres2. The C parser also runs the C preprocessor, and `clang` if it is installed, as external programs.

### Both libraries in one session

[`proofs/joined/`](../../proofs/joined/README.md) loads l4v’s `Access`, AutoCorres2 and Simpl together, at the releases above. Joe Heffer approved this on 30 December 2026, for these sessions only and at these releases. A new release, or use in another session, needs a new approval. How it differs from the two uses above:

* **A changed copy of AutoCorres2.** [`prepare.py`](../../proofs/joined/prepare.py) gives eight theories new names and changes one line of ML, so that AutoCorres2 knows the architecture by l4v’s name. It also shortens one proof by a step. The build makes the copy from the pinned release each time.
* **One `Word_Lib`.** AutoCorres2 is checked against the copy of this library in l4v. The proofs that need another fact than the one they were written with would fail.
* **The same C proofs, checked again.** The sources in `proofs/refinement/` are used as they are.
* **Axioms, oracles and review.** What is said above of the two libraries holds here too. `Thm_Deps.all_oracles` reports `holds_by_evaluation`, from l4v, and nothing else for the theorems in the README. This was checked by hand on 30 December 2026. `THM-18` itself is still checked without l4v, in `Agentic_C_Checks.thy`.

## End-to-end confidentiality (`THM-09`)

`Agentic_Confidentiality.thy` proves `dynamic_confidentiality`. Take two systems that look the same to an observer at level L, and run the same supervisor requests and the same domain programs in both. If the sanitisers release the same visible messages, the two still look the same to the observer at the end. The run can grant, mint, narrow, revoke, taint and declassify in any order, domains can pass capabilities on, and [tool servers](#tool-servers) can run any program. The corollary `external_service_learns_only_releases` starts from boot: what an external service receives depends on the secrets only through the released messages.

The theorem assumes a [`tight` configuration](#configuration-condition), the state invariant `sys_ok` in both systems, and [`callers_ok`](#shared-call-capabilities) in one of them. Every run from boot keeps both invariants, so the corollary does not mention them. `Agentic_Checks.thy` has a counterexample for each hypothesis.

The proof shows that one step keeps the two systems alike:

* **Clean-up** (`settle_consistent`). An outbound right on an object within L is held by a domain within L, because the configuration is `tight`. The observer already sees that domain’s capabilities, so both runs drop the same messages and wipe the same buffers.
* **Narrowing** (`narrow_consistent`). A capability records the rights that each ancestor was issued with. If the observer sees a descendant, both runs accept the request or both refuse it.
* **Taints** (`raised_consistent`). A tool’s reply can taint several callers, and the two runs may have different callers above L. Raising them one at a time gives the same state as raising them together (`raise_fold`), so neither the order nor the number of raises shows.
* **Actions above L** are bounded by the lemmas behind `THM-08`.
* **Tool servers** (`serve_consistent`). A tool within L does the same in both runs. A tool above L changes nothing that the observer sees (`high_serve`).

### Tool servers

A tool server is an arbitrary function from everything within its tool’s label to its next action (`server` in `Agentic_Flow_System.thy`), so a compromised server is included. It can take in its whole queue or one message, answer one held call or all of them, write anything to its server’s buffers, or do nothing. The monitor takes no part.

Taking one message (`SrvAccept`) gives no answer and names a badge. The server takes the oldest queued message with that badge, or, if there is none, the oldest call that it holds, because on seL4 the holder of `call` can also send one way. This is how the real servers work: they receive one message at a time.

The proof needs one condition on the configuration, `covering_buffers`: each buffer of a tool’s server has at least the tool’s label. `needed_covering_buffers` proves that without it a server can copy a secret to a buffer that the observer sees. No tool in the seL4 system [has a label](../../sandbox/system/include/agentic/system.h), so the system meets it.

The model gives each tool its own server program. A server with several tools is covered only as far as each tool acts on what is within its own label.

### Servers that remember, and sanitisers that count

In `THM-09` a server chooses its action from what it can read at that moment, and a sanitiser accepts a message by its filter alone. Real code differs in two ways, and `Agentic_Server_Code.thy` proves that neither matters.

* **A server that has been taken over can say that it dropped a client’s messages, and keep them.** `confidentiality_with_memory` lets every server act on everything that it could read at each of its earlier turns, which includes every message it ever received. The result is the same as in `THM-09`. The server’s label already covers what it was sent, and it can only write where that label allows. `never_forgets` and `keeps_what_it_saw` show that these are more servers than `THM-09` has: one of them can still use a message after the clean-up. What a clean-up needs from an honest server is that its *other* clients are not disturbed, and that is in the [contract for the C code](../../proofs/calls/README.md#the-tool-servers).
* **The real sanitiser lets eight messages through for each badge.** In the theorem a sanitiser may refuse a message for any reason that depends on the earlier messages with the same badge, which covers the quota. A refusal could tell one client what another had sent, but only if two domains held the same badge. `one_holder_sup` proves that they never do.

`external_service_with_memory` starts from boot, as `external_service_learns_only_releases` does. `confidentiality_with_memory_nonvacuous` is an example run that meets the conditions.

These theorems assume more than `THM-09` does: no domain passes on or copies a capability, and no request gives out the right to do so. seL4 enforces this for our agents, which hold no capability with the grant right. A shared badge could make the quota a channel between its holders. They are not registered theorems. They are about the model, and are not yet joined to `THM-17` or `THM-18`.

### Limits of the confidentiality theorem

* **It covers only an image whose table is [`tight`](#configuration-condition).** This applies to `THM-17` too. The test `WhatConfidentialityAssumes` ([`test_capdl_description.py`](../../sandbox/tests/test_capdl_description.py)) reads each image’s table:
  * **The agent image** meets the condition, with and without labels.
  * **The sandbox image** does not, so neither theorem covers it. The only cause is `credential-store`, whose endpoint admits `LABEL_CREDENTIALS` and has no label ([known limits](sandbox.md#local-tool-protection-domains)).
  * **The scenario image** takes its labels from each scenario, and some break the condition. A tool without a clearance, as in BEN-007, admits every label.
* **A trusted server is not proved to deserve it.** What a tool holds from the start counts as visible at the tool’s label. `credential-store` holds secrets, and its endpoint has no label, so the theorem does not say that it keeps them. The code of `credential-store` and the sanitiser has [contracts, proved from the C code](../../proofs/calls/README.md#the-tool-servers), but no theorem joins these to `THM-17` or `THM-18` yet. That each contract is what we need is for a person to judge. The code that receives messages, passes them to the tool and answers has a contract too, and so has the clean-up of the other servers. What the other servers do with a request does not matter here, because their labels contain it.
* **The schedule and the supervisor’s requests are the same in both runs.** Timing channels, and a supervisor that reacts to secret data, are not covered.
* **Every request completes.** A tool server that has seen a secret can choose not to answer the monitor’s clean-up request. The client then stays suspended, which others may notice, so each request that waits for a server can give away at most one bit. This is a covert channel next to timing.
* **The filter is trusted**, as for `THM-08`.
* **The theorem is about `Agentic_Flow_System.thy`.** `rrun_see` carries it over to the [semantics](#one-authority-two-views). [`THM-17`](#refinement-microkit-and-upstream-l4v-c6-c7) proves the same for the C monitor.

## The C monitor and the kernel together (`THM-18`)

`THM-17` takes it as given what each platform call does. The proofs in [`proofs/integrity/`](../../proofs/integrity/README.md) show, from seL4’s abstract specification, what some of these calls do. `THM-18` (`kernel_confidentiality`) joins the two. It is about runs in which the C monitor and a kernel move together (`real_run`), from start-up. If the kernel meets six conditions, and the hypotheses of `THM-17` hold, then for two runs with different secrets:

* at the end of each run, the kernel’s state shows everything that the C proof says of it (`stands`)
* what an observer within L can see is the same in both.

### How the two sides are joined

Each side is an Isabelle session with a large library of its own: AutoCorres2 (from the AFP) for the C code, and l4v for seL4. So they meet in [`Agentic_Kernel_View.thy`](../../proofs/theories/Agentic_Kernel_View.thy), which uses neither library. It defines what the core is told of the kernel (`shown`), what each platform call should change (`plat_effect`), and the conditions. `THM-18` is proved for any kernel that meets them. [`Agentic_Kernel_Shows.thy`](../../proofs/integrity/Agentic_Kernel_Shows.thy) defines the kernel `sel4` from l4v’s specification and proves the first two conditions of it. [`Agentic_Memory_Shows.thy`](../../proofs/integrity/Agentic_Memory_Shows.thy) adds the calls about memory, as `sel4_memory`, and proves the next two. [`Agentic_Servers_Show.thy`](../../proofs/integrity/Agentic_Servers_Show.thy) adds the tool servers, as `sel4_served`, and proves all six of it.

| Condition | What it says, after any call and whatever untrusted programs do | State |
| --- | --- | --- |
| `stops_follow` | A domain that the core has stopped is stopped | Proved for `sel4_served` (`served_stops_follow`) |
| `tools_follow` | The holder’s slots hold exactly the grants of tools that the core has recorded | Proved for `sel4_served` (`served_tools_follow`) |
| `memory_follows` | Each domain can reach the memory that the core has recorded, with those rights | Proved for `sel4_served` (`served_memory_follows`) |
| `contents_follow` | A call changes the contents of memory only as it should, such as by a wipe | Proved for `sel4_served` (`served_contents_follow`) |
| `messages_follow` | The messages that wait for a tool are the recorded ones, also after its server has been asked to drop some | Proved for `sel4_served` (`served_messages_follow`) |
| `programs_follow` | Agents and servers change memory and messages only as `c_outside` says | Proved for `sel4_served`, in two parts. In `proofs/integrity/`, each step between two calls shows the change that its event makes (`served_changes_follow`). In `proofs/refinement/`, every kernel with that property (`changes_follow`) meets `programs_follow` (`programs_follow_from_changes`) |

`Agentic_C_Checks.thy` has a counterexample for each of the 13 hypotheses. The witness is a kernel that keeps a copy of what the C proof says (`mirror`), so it shows that the conditions fit together, and says nothing about seL4. `sel4_kernel_witness` shows separately that `sel4` can be in a state that fits what the core is told, and that a call to suspend a domain starts from there. `sel4_memory_witness` and `sel4_served_witness` do the same for the other two.

**Isabelle checks the join.** [`proofs/joined/`](../../proofs/joined/README.md) loads both sides into one session. `c_sel4_follows` says that `sel4_served` meets the six conditions as the kernel under the C monitor, and `sel4_confidentiality` is `THM-18` for that kernel, with no condition on the kernel left. [`programs_covered`](../../proofs/joined/README.md#what-programs-do-on-sel4) says that whatever programs do on seL4 between two requests, the run stays one that this theorem is about. [`pair_covered`](../../proofs/joined/README.md#two-whole-runs-with-different-secrets) compares two whole runs with different secrets, in which the programs, the events and the schedule can differ outside L. AutoCorres2 and l4v have theories with the same names, so this session uses [a copy of AutoCorres2 with new names](../../proofs/joined/README.md#how-both-libraries-fit-into-one-session).

Isabelle cannot check that the definitions on the two sides describe the same system. A reader has to check by hand that:

* `sel4_does` lists the kernel calls that `platform_sel4.c` makes for each platform call. [`proofs/calls/`](../../proofs/calls/README.md#what-is-proved) proves the lists for suspending, resuming and grants of tools, in a session of its own. For memory, compare `memory_runs` with the theorems about mapping and stores there
* the numbers that `core.c` uses for domains, slots and objects mean the same on both sides (`num`, `keys`, `tools`). `sel4_served` takes them as parameters, and the theorem holds for any choice that meets its conditions. `same_numbers` states what “the same” means

### Everything that is still assumed

This list is for the image that runs an agent, from start-up to seL4’s abstract specification. Each entry is an assumption of `THM-18`, or of the theorems about `sel4`.

| What | Where it appears | Where it is dealt with |
| --- | --- | --- |
| The tool servers’ part in a clean-up: a server that says it has dropped a client’s calls has done so, and it writes to no shared page meanwhile. Outside a clean-up, a server writes only to its own buffers | The definition of `sel4_served`, and `c_fills` | That it has dropped them is [proved from the C code](../../proofs/calls/README.md#the-tool-servers) of the shared part and of every server, but for closing a TLS connection. That it writes nowhere else is by what the image’s description maps. [The full list](../../proofs/integrity/README.md#tool-servers) |
| What a program is told in a step is what the event says | The definition of `sel4_served` | What seL4 lets a program find is [proved separately](../../proofs/integrity/README.md#what-a-program-learns-from-sel4), for each step of one run. [`pair_covered`](../../proofs/joined/README.md#two-whole-runs-with-different-secrets) compares two whole runs with different secrets. It has [assumptions of its own](../../proofs/joined/README.md#what-is-assumed-about-two-runs), above all that the steps within L match |
| A processor that looks for an interrupt keeps the registers of the program | `domain_learns`, which leaves this case open | [l4v’s model does not say so](../../proofs/integrity/README.md#a-gap-in-the-model-of-interrupts). Real processors do |
| No domain has a grant when the monitor starts, and the numbers of domains, tools, buffers and stores mean the same to the monitor and in the plan for seL4 | `start_covered` and `same_numbers`, which `programs_covered` uses | The boot task gives no grants. The numbers are for a person to check for each image |
| Which messages wait at a sanitiser. The theorem says nothing of them | `set_aside` in `c_sel4` | In the model a sanitiser answers at once. On seL4 a call to it can wait until the sanitiser runs |
| The start: when the monitor starts to wait, the kernel’s state shows what the core is told | `stands` in `real_run`. For `sel4` it includes the kernel’s invariants, `set_apart` and the plan of the slots (`in_place`), that the monitor holds each domain’s thread (`threads_held`), and that no party can reach a shared page that is not shared with it (`unshared`) | The plan, the kernel’s invariants and `set_apart` are [proved](../../proofs/integrity/README.md#from-boot) if the kernel’s own start-up code leaves its invariants true and the loader does what the description says. `threads_held` is supported by [tests](../../proofs/integrity/README.md#plain-conditions). `unshared` is what the image’s description says |
| A request’s effect on the platform is that of a list of platform calls, and the kernel carries out such a list | `real_step`. That a list with this effect exists is proved from the C code. That it is the list the C code makes is not stated | By reading [`Agentic_C_Monitor.thy`](../../proofs/refinement/Agentic_C_Monitor.thy), which gives each platform function its effect |
| `platform_sel4.c` makes the calls in `sel4_does`, and libsel4’s calls reach the kernel unchanged (`delivered`) | The definition of `sel4` | [`proofs/calls/`](../../proofs/calls/README.md) for the C code. `delivered` is about assembly, the processor and the monitor’s page tables |
| During a platform call no other program runs, except while the monitor asks a server. The monitor’s own program writes to a shared page only to wipe it | The definition of `sel4_memory` | The monitor has the highest priority on one core. The [C proof](../../proofs/calls/README.md#what-is-proved) covers its writes, at the monitor’s own addresses |
| The core asks for `write` only where the monitor’s capability to the page allows it | The definition of `sel4_memory` | If not, the domain gets less than recorded, and not more |
| Every kernel call succeeds and returns | `c_works`, and steps of `sel4` exist only where the specification gives a result | `THM-16` covers calls that fail, for `write` and `call` only. Confidentiality is not claimed after a failure |
| Only the supervisor can send requests at the start | [`proofs/refinement/`](../../proofs/refinement/README.md#between-requests) | seL4 [keeps it so](../../proofs/integrity/README.md#what-a-domain-can-do-between-requests) (`only_the_supervisor_sends`). For the start, the image’s description gives the capability to nobody else |
| Each action of a program is one step | The same | Requests to the kernel are. For shared memory there is [an argument](../../proofs/refinement/README.md#shared-memory), which needs a single processor, with a proof of one part (`small_write`). On seL4, a step that writes to several shared pages is [proved](../../proofs/integrity/README.md#what-a-domain-writes-to-shared-memory) to be a run of steps that write to one each. Still assumed is that a tool server’s request to the kernel changes at most one |
| What an answer from the kernel tells a program, besides messages and badges, is no more than its own slots | `dom_does` | [`request_tells`](../../proofs/integrity/README.md#what-a-program-learns-from-sel4) lists the answers and the capabilities that lead to them. [`same_request_alike`](../../proofs/integrity/README.md#the-same-answer-in-two-runs) proves that the domain’s own registers, slots and message buffer decide the answer, unless it waits for a message. It assumes that entering the kernel leaves the domain’s own message buffer and devices as they were (`own_kept`) |
| The supervisor’s requests, the schedule and which requests complete are the same in both runs | The two runs share the list of events | [Limits](#limits-of-the-confidentiality-theorem). Timing and a supervisor that reacts to secrets are not covered. In [`pair_covered`](../../proofs/joined/README.md#two-whole-runs-with-different-secrets) the schedule can differ, but the steps within L still have to match |
| The table is `tight`, runs stay within the limits, and the sanitisers release the same | Hypotheses of `THM-18` | A test for the first. [Whether a run fits](#whether-a-run-fits) for the second. The third is the policy itself |
| The code of the tool servers. Any server is allowed for in what it reads and writes. A clean-up is assumed to end what a server holds for one client and nothing else | The definition of `sel4_served`, which meets `messages_follow` | [Contracts](../../proofs/calls/README.md#the-tool-servers) proved from the C code: for all that the servers share, from the message to the answer, and for the clean-up of every server. Nothing joins them to `THM-18` by machine. In the model, [a server that keeps the messages](#servers-that-remember-and-sanitisers-that-count) changes nothing. What the servers do with requests is proved only for the sanitiser and `credential-store`. Closing a TLS connection is only tested |
| The loader puts the system into memory as described | `as_described`, through the start | No proof. `make sandbox-capabilities` compares part of it |
| The C compiler, and AutoCorres2’s reading of C | Every proof about C code | Not proved for our code. seL4 has a proof of its own binary for some platforms |
| seL4’s C code does what its abstract specification says | The definition of `sel4` | seL4’s own refinement proof, for `SEL4_KERNEL=verified`. We don’t build it |
| The hardware, including caches, TLBs and devices that write to memory | Everything | Not covered |
| Isabelle, and the definitions themselves | Everything | [The kernel patch](#soundness-bugs-in-isabelle2025-2), and review by a person ([#78](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/78), [#92](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/92)) |

The proofs about `sel4`, `sel4_memory` and `sel4_served` rest on the approach to integrity in [#90](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/90), whose approval is provisional. So does `sel4_confidentiality`. `THM-18` itself does not: a change to that approach would mean proving the six conditions again.

## Revocation as a covert channel (`THM-10`, `THM-13`, `THM-14`)

Revoking a capability must not tell an observer whether the victim held it or had a message queued. Three theorems in `Agentic_Confidentiality.thy` cover this. They are separate because they need different hypotheses, and the [statement check](#axiom-discipline-and-non-vacuity-c8-s7) accepts only hypotheses shared by every conclusion of a theorem.

| Theorem | What an observer at level L cannot tell | Extra hypotheses |
| --- | --- | --- |
| `revocation_no_covert_channel` (`THM-10`) | How two systems differ, by watching the same revocation or narrowing in both | Both systems satisfy the hypotheses below, and look the same at L beforehand |
| `high_revocation_invisible` (`THM-13`) | That a domain above L had a capability revoked or narrowed | No domain within L holds a capability derived from it, since its holder would see it go |
| `high_taint_rise_invisible` (`THM-14`) | That a domain above L lost access because its taint rose | None |

All three assume a [`tight` configuration](#configuration-condition), the state invariant `sys_ok` and [`callers_ok`](#shared-call-capabilities). `Agentic_Checks.thy` has a counterexample for each hypothesis. The witness `revocation_no_covert_channel_nonvacuous` satisfies the hypotheses of all three. It has a victim that holds a capability in one system and not in the other.

Each theorem is about one request. `THM-09` covers a whole run. Like `THM-09`, they do not cover timing, or a supervisor that chooses its requests by looking at secret data.

## Refinement, Microkit and upstream l4v (C6, C7)

* **Refinement (`THM-11`, `THM-16`, `THM-17`)**: `Agentic_Refinement.thy` states what an implementation has to show and what follows from it. An implementation is compared with `Agentic_Semantics.thy` alone. The abstract monitor policy theorems (`THM-01` to `THM-10`, `THM-13` and `THM-14`) connect to the C monitor in this way. The [theorems about the C monitor](../../proofs/refinement/README.md#the-main-theorems) prove the assumptions and draw the conclusions. The assumptions of its locale are in these groups:
  * **`monitor_step` and `monitor_safe`** cover the six requests that `core.c` handles. They are [proved from the C code](../../proofs/refinement/README.md#a-step-of-the-monitor), and so are `rel_*` and `safe_held`. `init_some` and `init_rel` are [proved for the set-up in `core.c`](../../proofs/refinement/README.md#the-start-in-the-model).
  * **`outside_step` and `outside_safe`** cover what `core.c` does not contain: agents’ actions, the kernel and the tool servers. They are [proved from stated assumptions](../../proofs/refinement/README.md#between-requests) about what seL4 lets a domain do. Its events include every action of a [tool server](#tool-servers), one at a time.
  * **`silent_step` and `silent_safe`** cover steps that the model does not have, such as a change of thread. They must leave the model’s state as it is, which is [proved for any step that leaves the monitor’s tables alone](../../proofs/refinement/README.md#between-requests). A write to part of a shared buffer is not such a step, because the buffer’s client can see it. It is [a step of the domain or the server](../../proofs/refinement/README.md#shared-memory) instead.
  * **`rel_taint`, `rel_held`, `rel_seen`, `rel_received` and `safe_held`** connect the relation with a domain’s taint, the capabilities it holds, what it has observed, whether it runs and what a tool has received. The conclusion is about these. Isabelle cannot check that they are defined from the C monitor, the kernel and the tool servers, so a person has to.

  Steps are relations and not functions, because a platform call can end in more than one way and AutoCorres2 gives the outcomes of C code as a set. Every outcome has to match. `monitor_some` and `outside_some` rule out an empty relation, of which everything would hold.

  In return, while every step fits and every platform call works:

  * the taint, rights and observations of every domain, and what each tool has received, are those of the model after the same events, in a state that satisfies I2 to I6 (`THM-11`)
  * two runs with different secrets that release the same messages look the same to an observer within L, if the configuration is [`tight`](#configuration-condition) (`THM-17`)

  A step has to match only if it `fits`: no copies ([seL4 has none](sandbox.md#copies)), no `grant` right, only rights that seL4 can give, and room within the C monitor’s limits.

  **After a platform call fails**, the monitor stops the domain for good and the model no longer describes the state. The exact match, and with it confidentiality, is therefore claimed only for runs in which every platform call works. One property is claimed for all other runs too, including requests that do not fit (`THM-16`): no domain that can run holds `write` or `call` on an object that its taint rules out. It needs the monitor to be able to suspend a domain whose change has failed, because nothing can stop a domain if the suspension fails as well. It also assumes that a platform call which fails never leaves a domain with more than before. A tool capability whose installation fails and cannot be undone would break that. This [cannot arise](../../proofs/integrity/README.md#giving-and-taking-back-a-grant), because seL4 never refuses the calls that undo it. `platform_sel4.c` would stop the holder for good all the same, which is [tested](../../sandbox/README.md#testing-the-kernel-calls). Extending the model with failures was rejected, since every theorem would then have to cover states that end in a stopped domain, for no stronger guarantee.

  **A failed request is a covert channel.** A tool server that has seen a secret can choose not to answer a clean-up. The client then stays suspended, which others may notice. That is at most one bit for each request that waits for a server, next to what timing gives away. We accept and state this limit. Closing the channel would mean that whoever holds `write` on a tool also takes its label, which would make one-way tools much less useful.
  * [`proofs/refinement/`](../../proofs/refinement/README.md) has the proof about the C code. AutoCorres2 turns `core.c` into definitions in Isabelle. A relation then connects the C state to the abstract state. The functions that only read the state, change a suspension count, clean up, cut a domain off from a server whose buffer it lost, or issue a capability have proved specifications about the C state. `clean_up` is proved to match `cleanup_one` followed by `leave_servers`, for the loss of rights from one capability. `cut_off` is proved to match `cut_cap`, and `raise_taint` to match `do_taint`, each followed by `leave_servers`. All six operations are proved to match the abstract model: `grant`, `mint`, `narrow`, `revoke`, `taint` and `declassify`. One theorem joins them: whatever message the monitor receives, it does what the model does with the action that the message names, or [refuses it and changes nothing](../../proofs/refinement/README.md#any-message). These proofs assume that every platform call succeeds. The README lists the requests that the C code refuses and the model does not. The check that a domain has the buffer that a badge selects is proved to give the same answer in the C code and in the model. The set-up functions, including the one that sets those badges, are proved to lead to a state that satisfies the relation. The C code cuts a domain off from a buffer’s server during the clean-up, and the model does so after it, so the two [are compared in parts](../../proofs/refinement/README.md#the-order-of-clean-up).
  * CI builds these sessions when `core.c`, a header it includes or a theory changes, and every night (`.github/workflows/refinement.yml`). A change to the C code that breaks a proof fails the build.
  * One relation, `base_state_rel`, holds between requests. Another, `op_state_rel`, also holds partway through one, while clean-up is unfinished. Both hold only while no domain has failed. The safety property above, for runs in which platform calls fail, is proved for all six operations, any arguments and any sequence of requests from start-up ([`requests_within_taint` and `start_within_taint`](../../proofs/refinement/README.md#when-a-platform-call-fails)). The part about every domain that can run assumes that suspending a domain never fails. A buffer’s own server is left out, as its access is set up at boot.
* **Microkit abstraction proofs (C6)**: if the sandbox moves from a dedicated capability monitor to an extended Microkit ([sandbox.md](sandbox.md#platform-c1)), Microkit’s SMT and Isabelle abstraction proofs must be updated to match the new dynamic capability operations.
* **Upstream l4v alignment (C7)**: [Proofcraft](https://proofcraft.systems/) restructured upstream [`l4v`](https://github.com/seL4/l4v) in September 2026 (the “architecture split”). Proof development tracks upstream `l4v` lag explicitly under metric **V6**, anchored to the pinned [`seL4/verification-manifest`](https://github.com/seL4/verification-manifest) (`default.xml`, recorded 2026-12-20):
  * `isabelle`: `refs/tags/Isabelle2025-2` (`ts-2025-2`)
  * `l4v`: `3f1683ca0e020a137c9c9ab3873eaecb0f8fa75f` (2026-12-18, post–September 2026 architecture split)
  * `seL4`: `6afa59fbcddffdb7029ab5559c10a0cad5caaa74`

  `make test` fails if the kernel pin in [`sel4/tutorials-manifest.xml`](../../sel4/tutorials-manifest.xml) or `hpc/stanage/env.sh` differs from this `seL4` commit, or the `l4v` pin in `proofs/docker/Dockerfile` differs from this `l4v` commit. Move these pins together, to a set taken from the verification manifest. The check reads only this repository: it does not run the `l4v` proofs or ask whether upstream has moved on.

### What is assumed about the running system

`outside_step` covers everything that happens between two requests. Its parts have separate owners:

| Part | What is assumed |
| --- | --- |
| Agents | Nothing about their code. An agent is any program that acts on what it has been told and what it holds (`c_outside`) |
| The kernel | It lets a domain do only what [`Agentic_C_Outside.thy`](../../proofs/refinement/README.md#between-requests) says (`c_slot`, `dom_does`, `c_silent`). `THM-18` [names the parts](#how-the-two-sides-are-joined) that are proved from seL4’s specification, which include this, and [what is still assumed](#everything-that-is-still-assumed) |
| Tool servers that are not trusted | Nothing about their code. Each may be any program that reads whatever its tool’s label covers |
| Trusted servers | The sanitiser passes on only what its filter lets through, and `credential-store` puts secrets only into its labelled buffers. [Contracts](../../proofs/calls/README.md#the-tool-servers) for both are proved from their C code. `THM-17` does not use them |

seL4’s own theorems support the kernel’s part only in places. Its [integrity theorem](../../proofs/integrity/README.md) holds while permissions change, and limits what a domain can change. It says nothing about reading. seL4’s confidentiality theorem [does not apply to this system](../literature/reports/2026-12-27-p3-automated-review.md).

[A longer list](#everything-that-is-still-assumed) has every assumption of `THM-18`. No proof here covers what lies below:

* **Start-up.** The kernel’s start-up code has to leave the kernel’s invariants true, and seL4’s loader has to leave the state that the image’s description says. [What follows from both](../../proofs/integrity/README.md#from-boot) is proved. The [set-up in `core.c`](../../proofs/refinement/README.md#the-start-in-the-model) and [`start.c`](../../proofs/calls/README.md#what-the-start-does) have proofs too.
* **The compiler and assembly on AArch64.** The proofs about C code assume that the compiler keeps its meaning. The kernel’s entry and exit code, and the instruction with which a program enters the kernel, are assembly.
* **Devices with direct memory access.** The model of the hardware has none. A device that writes to memory by itself could change anything.
* **Timing.** No theorem mentions time, so timing channels remain.
* **x86-64.** seL4 has no proof of integrity for it, so [no theorem about the kernel](../../proofs/integrity/README.md#what-is-not-proved) covers the x86-64 images.

### Whether a run fits

`THM-17` compares two runs with different secrets, and assumes that both stay within the limits. If no agent tries to copy a capability, it is enough to know this of one run (`run_fits_same`). The limits concern what is held, and that does not depend on data. `authority_ignores_data` proves this for the model, for any requests that do not give out `grant`, any tool servers, and any agents that never copy a capability:

* Whoever can read memory or call a tool already carries its label. Reading, calling and being answered therefore taint nobody.
* No domain has the right to pass a capability on, or has a way to copy one ([seL4 has neither](sandbox.md#copies)).
* The supervisor’s requests are the same in both runs.

## Axiom discipline and non-vacuity (C8, S7)

Isabelle’s kernel rejects unsound proof steps, but it cannot detect a misleading specification, an unintended assumption, or a vacuous theorem (for example, an invariant implication whose premise is unsatisfiable). This risk grows sharply when proofs are generated or assisted by AI.

The repository enforces these safeguards:

* **Zero new axioms (V3)**: `proofs/audit.py` scans every `.thy` file (outside nested `(* ... *)` comments, strings and documentation cartouches) for `axiomatization`, `oracle`, `quick_and_dirty` and `Skip_Proof`. Quoted or cartouche-wrapped `quick_and_dirty` and `skip_proofs` inside outer-syntax `[[ ... ]]` attributes are also rejected. It also scans embedded ML blocks (`ML`, `ML_prf`, `ML_val`, `ML_command`, `setup`, `local_setup`, `declaration`, `tactic`, `raw_tactic`, `method_setup`, `attribute_setup`, `simproc_setup`, translations, `oracle`) and referenced `ML_file` / `SML_file` targets (stripping nested SML comments while keeping string literals visible) for `Skip_Proof`, `quick_and_dirty`, `add_oracle`, `add_axiom`, `cheat_tac` and `oracle`, and fails on missing or escaping `ML_file` paths.
* **No ML**: a theory may not run ML, apart from [five known blocks](#who-has-reviewed-the-ml). See [below](#keeping-ml-out-of-theories).
* **Non-vacuity witnesses (V4)**: every `[[theorem]]` marked `dynamic_policy = true` in `project/plan.toml` must declare a `witness` lemma. When the theorem is marked `proved`, `audit.py` requires the witness lemma to exist in the same theory and contain no `sorry` or `oops`.
* **Proofs are built**: a theorem marked `proved` must be in a theory that `proofs/theories/ROOT` or `proofs/refinement/ROOT` builds, directly or through an import. The first may extend only `HOL` or `Pure`, and the second AutoCorres2. Both may set only the option `timeout`, because other sessions or options let a build pass without checking every proof (`quick_and_dirty`, `skip_proofs`, `condition`).
* **C proofs are held to the same rules**: `Agentic_C_Checks.thy` does for the theorems in `proofs/refinement/` what `Agentic_Checks.thy` does for the others, with the same ML. Below, “the check theory” means either. See also [what differs for the C proofs](#auditing-the-c-proofs).
* **Statements are fixed**: see [below](#keeping-statements-and-definitions-fixed).
* **Hypotheses are needed**: each `assumes` of a proved theorem is listed under `[theorem.hypotheses]` in `project/plan.toml` with a lemma in the check theory that says the theorem is false without it. See [below](#showing-that-each-hypothesis-is-needed).
* **Planted errors are caught**: see [below](#planted-errors).

### Keeping ML out of theories

ML is the language that Isabelle is written in, and a theory can contain it. ML can turn on `skip_proofs` around one theorem and replace `Thm_Deps.all_oracles`, which the checks below rely on. A false theorem then builds, and none of the checks inside Isabelle can be trusted. The audit therefore rejects ML before Isabelle runs ([`proofs/ml_guard.py`](../../proofs/ml_guard.py)). It lists what is allowed, because a list of forbidden names misses whatever nobody thought of:

* **Commands**: only listed commands may be used. All others in `Main` are rejected, including `ML`, `setup`, `attribute_setup`, the translation commands, and `code_printing`, which puts ML into generated code that Isabelle then runs.
* **Proof methods**: `tactic` and `raw_tactic` are rejected. They are the only methods in `Main` that take ML.
* **Document text**: Isabelle runs the ML in `text \<open>@{ML ...}\<close>` and the proof in `@{lemma ...}`. Only formatting and antiquotations that print a term, type or fact are allowed.
* **Imports**: only project files, `Main` and `Complex_Main`. Another library theory can add its own way to run ML, as `HOL-ex.Cartouche_Examples` does with the method `ml_tactic`.
* **Text that could be read in two ways**: characters outside ASCII, numeric character codes and `{*` verbatim delimiters are rejected. Isabelle treats the character `‹` as ordinary text and not as `\<open>`, so it could make the audit take a command for part of a comment.

The audit also rejects two things that need no ML:

* **Circular definitions**: `overloading … (unchecked)` turns off Isabelle’s check that definitions are not circular. Two constants that are each defined from the other then prove `False`, and `Thm_Deps.all_oracles` reports nothing.
* **Settings of AutoCorres2** that skip a proof, or that take what a comment or prototype in the C code claims as given (`c_parser_assume_…`, `sorry_modifies_proofs`, `skip_umm_proofs`).

The check theories need ML for their own checks. The audit accepts a block there only if it matches a stored hash of the known text, in which the names of the checked facts may vary, or if it consists of `check_statement` calls on named facts. Any other change to that ML fails the audit until its hash in `ml_guard.py` is changed too.

#### Who has reviewed the ML

Claude, the AI agent that wrote much of this project, reviewed all five blocks on 29 December 2026, in a separate session from the ones that wrote them. We have no record of a review by a person. [Issue 104](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/104) asks an Isabelle expert to.

| Block | What it does | Could it let a bad theorem through? |
| --- | --- | --- |
| The oracle check | Fails if a listed fact depends on an oracle | Not by itself, but it sees only the facts it is given. The audit checks the list |
| `check_statement` | Compares parsed statements, as [below](#showing-that-each-hypothesis-is-needed) | We found no way |
| `Cached_Theory_Simproc.init_thy` | Prepares AutoCorres2’s simplifier | No. The simplifier’s results go through the kernel |
| The `setup` in `Agentic_C_Monitor.thy` and the one in `Agentic_Platform_C.thy` | Tell AutoCorres2 that the listed C functions read and change only the platform’s state, or the record of calls | No. `declare_prototype` then has to prove it for each function. A missing name makes AutoCorres2 assume that the function may change anything |

The review also tried to get a false theorem past the audit. It found these ways, which no theory of ours used. All are now rejected:

* `(unchecked)`, as above, in any theory.
* ML after a variable and a dot. In `typ 'a.ML`, Isabelle ends the variable at the dot, and reads `.` as a proof step and `ML` as a command. The audit read one name.
* In `proofs/calls/` only: an import of a library theory with a proof method that runs ML, a `ROOT` option that skips the session, and a list for the oracle check that leaves out a theorem. The audit had not covered this directory’s imports, `ROOT` or list.

The first two are among the [planted errors](#planted-errors), and tests cover the rest.

These limits remain:

* An agent that can edit the theories can also edit `ml_guard.py`, its hashes, the other checks or the workflow. Only review by a person prevents that.
* The audit reads Isabelle’s syntax with its own scanner. A difference between the two that nobody has found could still hide a command.
* The lists hold the commands and methods of `Isabelle2025-2`. A unit test fails when the project moves to another version, and a person must then review the new commands.
* Isabelle, its HOL library and Poly/ML are trusted, and no second program checks the proofs. Tools that a proof calls, such as `metis`, run Isabelle’s own ML.
* The proof skeleton is a separate session. Its theories are audited in the same way, but its `ROOT` allows `sorry`, so nothing in it counts as proved.

### Auditing the C proofs

The theories in `proofs/refinement/` follow the rules above, except where AutoCorres2 makes that impossible:

* **Imports**: they may also import `AutoCorres_Main` and `More_Word`, and no other library theory.
* **Commands**: AutoCorres2 and what it uses add 34 commands to those of `Main`. Six of them read C code, and only `Agentic_C_Monitor.thy` may use those. Of the others, only `method` is allowed, which combines existing methods.
* **Comments in the C code**: none may start with `/**`. The C parser takes what follows for an instruction, such as `DONT_TRANSLATE`, which makes it skip a function’s body.
* **ML**: two `setup` commands are allowed, each only with its [known text](#who-has-reviewed-the-ml). One prepares a theory for AutoCorres2’s simplifier. The other, in `Agentic_C_Monitor.thy`, says which C functions change the platform’s state.
* **Snapshots**: AutoCorres2 generates the definitions of the C functions, so a snapshot cannot show them. It shows the commands that read [`core.c`](../../sandbox/monitor/src/core.c) and its headers instead. A change to the C code also changes what these theorems say, and it appears only in the diff of the C code.
* **`sorry`**: none is allowed. There is no skeleton for these proofs.

The theories in `proofs/calls/` follow the same rules, for `Agentic_Platform_C.thy` and `Agentic_Serve_C.thy`, which read [`platform_sel4.c`](../../sandbox/monitor/src/platform_sel4.c) and [`serve.c`](../../sandbox/monitor/src/serve.c), and `Agentic_Library_C.thy`, which reads [`libsel4.c`](../../proofs/calls/libsel4/libsel4.c), a part of [seL4’s own library](../../proofs/calls/README.md#sel4s-library). Six more theories read the code of the [tool servers](../../proofs/calls/README.md#the-tool-servers). The `setup` in the first says which kernel calls change only the record of calls. `Agentic_Call_Checks.thy` runs the check on oracles, and the audit makes sure that it covers every theorem in the directory. [`library_imports.py`](../../proofs/library_imports.py) fixes the sessions, their imports and their files. Their theorems are not registered, so there is no snapshot, and no proof that each hypothesis is needed.

AutoCorres2 itself contains ML and is trusted, as Isabelle is. The proofs that it generates go through Isabelle’s kernel. Its translation of C into Isabelle does not, so it is trusted too.

### Soundness bugs in Isabelle2025-2

The kernel of `Isabelle2025-2` has bugs through which `False` can be proved with no axiom, `sorry` or oracle. No check above would notice, because each relies on the same kernel.

| Bug | Reported | What `make check-unifier` does |
| --- | --- | --- |
| Higher-order unification can give an ill-typed result | [arXiv 2612.26284](https://arxiv.org/abs/2612.26284) | Checks the type of every result that the kernel takes from the unifier ([`typed_unify.ML`](../../proofs/unifier/typed_unify.ML)). An ill-typed one ends the process, so no proof method can recover from it |
| Resolution can rename an unknown of a rule in one place and not in another | [isabelle-users, 27 October 2026](https://isabelle.systems/zulip-archive/stream/247541-Mirror.3A-Isabelle-Users-Mailing-List/topic/.5Bisabelle.5D.20Soundness-critical.20issues.20in.20thm.2EML.html) | Uses Isabelle’s own fix |
| Higher-order unification can assign a variable a term that contains it | [isabelle-users, 25 November 2026](https://isabelle.systems/zulip-archive/stream/247541-Mirror.3A-Isabelle-Users-Mailing-List/topic/.5Bisabelle.5D.20Kernel.20soundness.20patches.html) | Uses Isabelle’s own fix |

`make check-unifier` checks the proofs again in a copy of Isabelle with these changes, with Pure and HOL rebuilt in the same way. CI does this each night for every session that counts as proof: the main one, the AFP comparison, the C refinement proofs, the [kernel call proofs](../../proofs/calls/README.md), the [integrity proofs](../../proofs/integrity/README.md) and the [join](../../proofs/joined/README.md) of the C proofs with those. The last two include the parts of l4v that they rest on, and this is their only build in CI.

The fixes for the last two are one commit in Isabelle’s development version, applied unchanged ([`soundness.patch`](../../proofs/unifier/soundness.patch)). `Isabelle2026` does not have them either, so moving to that release would not be enough. The author of the fixes says that the bugs are hard to trigger, and that users need not patch their release. We do, because AI agents write many of our proofs, and a search for proofs can come across what a person would not.

AutoCorres2 needs a small change to work with the fixed unifier. The AFP’s development version has it, and we apply it to the copy that this check uses ([`autocorres.patch`](../../proofs/unifier/autocorres.patch)).

* The copy tests itself while it is built ([`soundness_test.ML`](../../proofs/unifier/soundness_test.ML)). Three ways to use the renaming bug and one circular assignment all succeed in the unchanged release, and all fail in the copy. The type check is tested on an ill-typed result made by hand, and not on the published example.
* The patched unifier is used everywhere, but its results are type-checked only where the kernel takes them, because the kernel certifies what is built from the others.
* It covers these bugs only. Isabelle is still trusted for everything else.
* A change to a proof is checked in this way only the night after it is merged.
* The proof skeleton is left out, because nothing in it counts as proved.

This can be removed when the project moves to a release with the fixes.

### Keeping statements and definitions fixed

An AI prover that cannot prove a statement may weaken it, or a definition it uses, and every proof can still pass. Two checks make such a change visible:

* The check theory restates each proved theorem and its witness in full, and proves each `check_<name>` from the original alone with `fact`. The session fails if the original gains an assumption or loses part of its conclusion. An ML block then fails if any of these theorems, or the `needed_` lemmas below, depends on an oracle anywhere in its derivation, which includes `sorry`.
* `proofs/statements/<id>.txt` holds the text of the theorem, its witness and every project definition they depend on. The audit fails when it is out of date. `make statements` rewrites it, so a change in meaning appears as a diff in the pull request.

`proofs/statements.py` finds the definitions by reading the sources, so that the audit runs without Isabelle. It follows names, notation, and names derived from a type or field, and where a name is declared twice it uses the later declaration, as Isabelle does. Two checks guard against leaving a definition out:

* **The audit rejects what it does not understand.** This covers commands it does not know or cannot follow (such as `lift_definition` and `quotient_type`), notation without a symbol to search for, symbols written as Unicode characters, an import other than a project file, `Main` or `Complex_Main`, and a session built from another directory.
* **Isabelle confirms the result.** The check theory exports where every constant and type is declared that the parsed theorem and witness depend on. `make check-proofs` and `make check-refinement` fail if a snapshot leaves one out.

A type synonym or abbreviation leaves no trace in a parsed statement, so Isabelle cannot confirm those, and finding them rests on the source text alone.

An agent can edit the restatement and regenerate the snapshot, or edit the checks themselves. The checks do not prevent that. They ensure that a reviewer sees it, and a person must read any difference in `proofs/statements/` and the check theories.

### Showing that each hypothesis is needed

For each hypothesis of a proved theorem, the check theory has a `needed_<hypothesis>` lemma: the negation of the theorem without that hypothesis. For `THM-12` these follow from `label_upgrade_leaks`, `flow_ok_needed` and `low_equiv_needed`. For `THM-02` to `THM-05` and `THM-07`, a state that no monitor reaches (`bad_state`) shows that `reachable` is needed. Adding a hypothesis therefore means proving that the theorem fails without it. This is checked twice:

* The audit builds the expected text from the statement and compares it with the lemma. It reads `assumes` in full, including unquoted terms and cartouches, and accepts only `fixes`, `assumes` and `shows`. It rejects any implication in the conclusion, and a theorem stated in a locale.
* `check_statement`, in the check theory, makes the same comparison on the statement as Isabelle parsed it. It also checks that none of the theorem, witness or `needed_` lemmas depends on an oracle, rejects a type variable restricted to a class that the project defines (which would hide an assumption in the theorem), and rejects non-default type-class constraints on `witness` and `needed_` lemmas (since an uninhabited or contradictory sort could prove them from `False`).

A hypothesis can still be hidden in a definition, or in a conclusion such as `P \<or> Q`. The snapshot shows both, but nothing asks for a counterexample.

### Planted errors

`proofs/planted_errors.toml` lists deliberate errors, such as a taint that does not cut off outbound rights, an object that admits every label, or an extra assumption in `THM-12`. `make check-planted` applies each to a copy and requires a named lemma, statement check, scenario or unit test to fail. It also requires the unchanged sources to pass. A copy is built only up to the theory whose lemma must fail, since later theories cannot change the result. Theories that an error cannot affect are checked once and shared: a copy checks again only the changed theory and those that depend on it. CI splits these errors between six runners, each of which also builds its own unchanged copy. If an error is not caught, nothing in the proofs or tests depends on that part of the definition.

* Errors in the Python reference model are run by `make test`. Errors in the theories need Isabelle and run in `.github/workflows/isabelle.yml`, on pull requests that change a file they depend on (`planted` in `scripts/ci_plan.py`) and every night.
* The C proofs have a list too, `[[c]]`, with errors in [`core.c`](../../sandbox/monitor/src/core.c), in the description of seL4 around it and in the definitions that `THM-11`, `THM-16` and `THM-17` rest on. `make check-planted-c` requires a named lemma in `proofs/refinement/` to fail for each. An error in the C code is slow to check, because AutoCorres2 has to read the code again. CI runs these in `.github/workflows/refinement.yml` (`planted_c` in `scripts/ci_plan.py`) and every night.
* `[[calls]]` has errors in the C code that makes the [kernel calls](../../proofs/calls/README.md) and in the [tool servers](../../proofs/calls/README.md#the-tool-servers). `make check-planted-calls` runs them, and so does CI with the proofs in `proofs/calls/` (`.github/workflows/calls.yml`).
* The host tests have [another list of errors in the C code](../../sandbox/README.md#testing-the-tests), which they must catch without Isabelle.
* Another kind, `[[audit]]`, holds errors that Isabelle accepts, such as ML that turns off proof checking. `make test` requires the audit to reject each. The Isabelle run requires Isabelle to accept each, which shows that the audit is what catches it.
* A caught error shows that a proof depends on the definition. It does not show that the theorem became false, since a proof can fail for a statement that is still true.
* The list is chosen by hand and covers only the errors on it. Add one for each new transition, and for each definition that a new theorem’s meaning rests on.

## AI-assisted proving and provenance (O10, S9)

AI-assisted and neurosymbolic proving tools are tracked through metrics **AI1** to **AI6**:

* Every theorem marked `proved_by = "ai-assisted"` or `proved_by = "ai-auto"` must link to a validated TOML record under [`proofs/provenance/`](../../proofs/provenance/) containing `theorem`, `model`, `prompt`, `tool_version` and `date` (metric **AI5**).
* Evaluation on a held-out benchmark drawn from seL4 and the Archive of Formal Proofs (**AI2**) must document checks for training-data contamination. See [Held-out benchmark](#held-out-benchmark-ai2).
* `benchmarks/proving/theorem_suite.toml` asks the prover for each proved theorem about the model in `project/plan.toml` again, with its theory cut just before it. Because the earlier lemmas remain, it tests only the last step and does not change **AI1**.
* Human effort (**AI3**), rejection/misleading-attempt rate (**AI4**) and compute cost (**AI6**) are recorded as manual `[[measurement]]` entries so AI speed-ups are backed by evidence rather than anecdote.

### Feedback loops

`IsabelleServerBackend` enables `show_states=true` by default and reuses the shared helpers in `isabelle_tools.py` to run an optional second pass in the same Isabelle session (under a `_tools/` subdirectory, after purging the first pass). `MockIsabelleBackend` mirrors this two-pass behaviour offline.

* **Sketcher Nitpick guard:** `Orchestrator` passes `run_nitpick=True` for Sketcher attempts when `use_nitpick` is enabled. Because an interactive Isabelle server accepts `sorry` with `ok=true`, open `sorry` sites are still checked by Nitpick; a confirmed counterexample rejects the sketch and marks the attempt failed. It is reported with the goal it refutes, because a false step does not make the lemma false.
* **Worker Sledgehammer hints:** `Orchestrator` passes `run_sledgehammer=True` for worker attempts when `use_sledgehammer` is enabled. Suggestions that reference an unproved lemma in the same snippet are filtered out before merging. Hints from different open proofs take turns, so that the few shown in a prompt cover each of them.
* **Bounded graceful fallback:** tool calls run on at most `max_tool_sites` open proofs (default 3) with a per-tool timeout (`tool_timeout_s`, default 10 s). If the second pass times out or drops the connection, the backend cancels the task, stops the session, and preserves the first pass’s errors and subgoals. `CheckResult.tools_error` and the agent log record why, so that a sketch Nitpick did not finish checking can be told apart from one with no counterexample.
* **Structured retry prompts:** failed attempts record their `subgoals` and `sledgehammer_hints` in `AttemptRecord`, the SQLite `RunStore` (migrating older `attempts` tables in place), JSONL exports, and `needs_human` escalation payloads. When `use_feedback` is enabled, subsequent worker waves receive deterministic formatted diagnostics covering failure category, proof snippet, errors, remaining subgoals, Nitpick counterexamples, and Sledgehammer hints. The latest counterexample stays in the prompt when newer failures would push it out.

Two limits apply when results are used as evidence:

* **Dependent attempts:** `pass@k` assumes independent attempts. With `use_feedback`, a later wave depends on the earlier ones, so use `--no-feedback` where that estimate matters.
* **Held-out facts:** Sledgehammer can name any fact that the theory can see, and its hints are not checked against `holdout.toml`. Obligations of the held-out suite are cut from their theories so that those facts do not exist. For any other suite of held-out facts, use `--no-sledgehammer`.

### Monitoring prover runs

An `eval` run reports to the [agent log](../../agentlog/README.md) as it works: the start and end of each attempt, obligations completed, and obligations left for a human. A run that crashes, hangs or is killed can therefore be seen from outside. The log is for watching runs. The SQLite run store and `summary.json` remain the evidence for metrics.

### Premise search and held-out facts

`python3 -m proofs.prover search` indexes the project’s theories with selected l4v and AFP sessions, at the versions pinned in `proofs/docker/Dockerfile`. It reads source text and does not run Isabelle, so it works without building l4v’s heaps. The [proofs README](../../proofs/README.md#searching-for-facts) describes its use and limits.

A proof worker that can look up a held-out lemma makes pass@k (**AI2**) meaningless, so held-out facts are removed before the index is built and never reach the saved copy:

* `benchmarks/proving/holdout.toml` lists the held-out facts, theories and sessions: the lemmas of the [benchmark](#held-out-benchmark-ai2), the l4v lemmas that follow from them, and the AFP entries they come from.
* Removing a fact also removes any declaration whose text contains the same proposition, such as a copy for another architecture or a locale assumption, and any `lemmas` alias that names it.
* An entry that matches nothing in an indexed session is an error, so a misspelt name cannot leave its lemma in the index.
* A lemma that was restated in different words, or that follows from a held-out one, is not detected. The benchmark has to list those itself.

The `eval` command retrieves from the project’s own theories only, because `Agentic_seL4` cannot load l4v or AFP facts. For the held-out suite it retrieves from what each cut theory can see.

### Held-out benchmark (AI2)

`benchmarks/proving/holdout_suite.toml` registers 24 lemmas that l4v and the AFP first published after 29 August 2026. `proofs/prover/holdout.py` turns each into two obligations:

* **Cut from the source:** the theory is kept up to the lemma and given a new name, and its comments and document text are removed. The lemma and everything after it are absent, so neither a proof nor Sledgehammer can use them.
* **Original and renamed forms:** the renamed form replaces every name that the theory declares and the variables of the statement. Names from imported theories stay, and so do the few that Isabelle also uses.
* **Named, not quoted:** the register holds the location, date and SHA-256 digest of each statement. The repository is public, and quoting the statements would help to put them in training data. A statement that no longer matches its digest is an error.
* **Dated:** `eval` refuses a live run on the suite without `--model-cutoff`. It reports lemmas published after that date apart from the others, and the two forms apart from each other.
* **Audited in part:** the theory text before a lemma comes from pinned sources that use ML and imports the audit forbids. The auditor therefore reads only the statement and the generated proof.

`python3 -m proofs.prover holdout` checks the register and the rebuilt lemmas, and with `--baseline` compares them with older sources. `make test` runs the part that needs no sources. The [protocol](../proposals/holdout-protocol.md) gives the checks, their limits and the rules for reporting. An `AI2` figure needs at least 12 lemmas published after the model’s cut-off, and attempts are not committed because they contain the statements.

## Open questions

* Should tool endpoints meet the `tight` condition, or should the reference model taint a tool server with what its clients send it?
* How should the [bounded-deducibility instance](#the-run-bound-as-bounded-deducibility-security) be specialised to the concrete sanitiser interface in `monitor.h`?
