# seL4’s integrity theorem

`Agentic_Integrity.thy` applies seL4’s own [integrity theorem](../../docs/literature/papers/sewell2011-sel4-integrity.md) to the policy that [`Agentic_Integrity_Policy.thy`](../theories/Agentic_Integrity_Policy.thy) builds for the sandbox. It imports the theorem from seL4’s proofs, [l4v](https://github.com/seL4/l4v), so it is a session of its own. `Agentic_seL4` still imports nothing but HOL, and no registered theorem depends on this one.

```bash
make check-integrity    # needs Docker, 16 GB of memory, and 2 GB of disk besides the images
```

The first run also checks the parts of l4v that the theorem rests on. That takes 35 minutes to an hour on four to eight cores. Later runs take about a minute, because the results are kept in `workspace/.isabelle-integrity`. CI runs only `scripts/isabelle.sh typed-unifier joined`, each night, which includes this session. This checks everything, l4v included, in an [Isabelle with later soundness fixes](../../docs/spec/proofs.md#soundness-bugs-in-isabelle2025-2). Run `make check-integrity` before you merge a change here.

| File | Purpose |
| --- | --- |
| `Agentic_Integrity.thy` | The theorems below, and an example state |
| `Agentic_Monitor_Calls.thy` | The theorems about [calls on the list](#from-the-c-codes-calls-to-the-kernels-requests) of `proofs/calls/`. It reads that list from `../calls/Agentic_Kernel_Calls.thy` |
| `Agentic_Monitor_Plan.thy` | The theorems about [the monitor’s slots over a whole run](#the-monitors-slots-over-a-whole-run) |
| `Agentic_Monitor_Bounds.thy` | The theorems about [what the monitor’s calls change](#what-the-monitors-calls-change) |
| `Agentic_Monitor_At_Work.thy` | [An example in which the monitor makes a call](#an-example-in-which-the-monitor-makes-a-call) |
| `Agentic_Start_Up.thy` | The theorems about [the slots at the start](#the-monitors-slots-at-the-start). It reads the description of the agent’s image from `../calls/Agentic_Agent_Layout.thy` |
| `Agentic_From_Boot.thy` | The theorems about [the state after start-up, and runs from boot](#from-boot) |
| `Agentic_Suspend.thy` | The theorems about [suspending and resuming a domain](#suspending-and-resuming-a-domain) |
| `Agentic_Grants.thy` | The theorems about [giving and taking back a grant](#giving-and-taking-back-a-grant) |
| `Agentic_Domains.thy` | The theorems about [what a domain can do between requests](#what-a-domain-can-do-between-requests) |
| `Agentic_Call_Again.thy` | The theorems about [a call that is made again](#a-call-that-is-made-again) |
| `Agentic_Page_Calls.thy` | What one call to map or unmap a page changes |
| `Agentic_Memory.thy` | The theorems about [mapping, unmapping and wiping memory](#mapping-unmapping-and-wiping-memory) |
| `Agentic_Programs_Show.thy` | The theorems about [the contents of shared memory](#what-a-domain-writes-to-shared-memory) while domains run |
| `Agentic_Kernel_Shows.thy`, `Agentic_Memory_Shows.thy` | The theorems about [what seL4 shows the monitor](#what-sel4-shows-the-monitor) |
| `Agentic_Domain_Shows.thy` | The theorems about [messages and grants](#messages-and-grants) |
| `Agentic_Servers_Show.thy` | The theorems about [tool servers](#tool-servers), and the kernel that meets all six conditions |
| `Agentic_Kernel_Tells.thy`, `Agentic_Program_Learns.thy` | The theorems about [what a program learns from seL4](#what-a-program-learns-from-sel4) |
| `Agentic_Programs_Alike.thy`, `Agentic_Same_Answers.thy` | What a domain has to itself, and [the same answer in two runs](#the-same-answer-in-two-runs) |
| `ROOT` | The session. `proofs/library_imports.py` fixes its text |

## What is proved

| Theorem | Meaning |
| --- | --- |
| `copied_policy_wellformed` | The definitions that `Agentic_Integrity_Policy.thy` copies from l4v say the same as the originals |
| `state_policy_refined` | If what the parties hold in a kernel state keeps the [three rules](../../docs/spec/sandbox.md#conditions-of-sel4s-integrity-theorem), our policy is one that l4v accepts for that state |
| `kernel_entry_integrity` | Then one system call, fault or interrupt while an untrusted party runs changes only what that policy allows |
| `memory_unchanged` | Memory of another party stays the same, unless the untrusted party has the right to write to it or it is a thread’s message buffer |
| `capabilities_unchanged` | Every capability in another party’s CNode stays the same. The one exception is a reply capability that answers the untrusted party, which may disappear |
| `set_apart_keeps_rules` | The three rules follow from [plain conditions](#plain-conditions) on capabilities, threads, page tables and derivations, together with the kernel’s own invariants |
| `kernel_entry_keeps_rules` | One entry by any untrusted party leaves a state in which the rules still hold for every untrusted party, and in which the next of them may enter. So untrusted programs cannot break the rules through the kernel, whatever they ask of it |
| `program_step_integrity` | What a program does between kernel entries changes only what that policy allows |
| `run_keeps_rules` | The rules also hold after a [whole run](#a-whole-run) of untrusted parties: any number of kernel entries, interrupts, and steps of their programs |
| `run_memory_unchanged` | Over such a run, memory of another party stays the same if no untrusted party had the right to write to it at the start, and it was no thread’s message buffer |
| `run_capabilities_unchanged` | Over such a run, a CNode of another party keeps every capability, with the same exception for replies |
| `monitor_entry_keeps_rules` | One kernel entry by the monitor also leaves the rules in force for every untrusted party, if the monitor asks only for [what it may do](#the-monitors-own-calls) |
| `system_run_keeps_rules` | The rules hold after any run in which untrusted parties and the monitor take turns, in any order, if each of the monitor’s entries meets those conditions |
| `listed_call_may_do` | Every call on the [list](../calls/README.md#the-list) that `proofs/calls/` proves for the C code is one that `may_do` allows, under [these conditions](#from-the-c-codes-calls-to-the-kernels-requests) |
| `listed_call_keeps_rules` | So the rules still hold after any call on the list |
| `listed_run_keeps_rules` | They also hold after any run in which untrusted parties and the monitor take turns, if the monitor enters the kernel only for calls on the list and interrupts |
| `planned_run_keeps_plan` | Over such a run, the monitor’s slots [always hold what start-up planned](#the-monitors-slots-over-a-whole-run), if they do at the start. The rules hold too, and nothing is assumed about the slots in between |
| `passed_on_call_carries` | If seL4’s library passes a call on, and the kernel starts from the registers and memory that it left, then `carries` holds, and the kernel handles the right kind of system call |
| `library_run_keeps_plan` | So `planned_run_keeps_plan` holds [without assuming `carries`](#the-message-of-each-call), for a monitor that enters the kernel through seL4’s library |
| `planned_run_follows_plan` | So `follows_plan` and `alone`, which `listed_call_may_do` asks for, hold at each of the monitor’s turns |
| `monitor_entry_calm` | One kernel entry of the monitor changes [no memory outside the threads’ message buffers](#what-the-monitors-calls-change) |
| `monitor_entry_within` | It also gives nobody the right to write to memory, or to send to an endpoint, if neither they nor the holder of the monitor’s CNode had that right before |
| `planned_run_memory_unchanged` | Over a run in which chosen untrusted parties and the monitor take turns, memory stays the same if none of them owns it or has the right to write to it at the start, and it is no thread’s message buffer. So what the monitor does for one domain leaves the private memory of another alone |
| `planned_run_capabilities_unchanged` | Over such a run, every slot of a CNode that belongs to someone else, or to the monitor, keeps its capability, apart from [the slots that the monitor refills and three exceptions](#what-the-monitors-calls-change) |
| `library_run_memory_unchanged`, `library_run_capabilities_unchanged` | The same for a monitor that enters the kernel through seL4’s library |
| `suspend_stops` | After the monitor’s call to suspend a domain, the domain’s thread is [stopped](#suspending-and-resuming-a-domain), every other thread is in the state it was in, and the answer to the monitor says that nothing went wrong |
| `resume_starts` | The same for the call to resume a domain, after which it is not stopped |
| `suspend_as_assumed`, `resume_as_assumed` | The same in the words of [`Agentic_C_Plat.thy`](../refinement/Agentic_C_Plat.thy), on which `THM-17` rests: the call changes whether this domain runs, and no other |
| `stopped_waits_nowhere` | A stopped thread waits in no queue of an endpoint or notification, and nobody holds a capability to answer it |
| `stopped_until_resumed` | A stopped domain stays stopped over any run of untrusted parties and the monitor in which the monitor does not resume it |
| `install_as_assumed` | If each of the calls that install a grant works, the holder’s slots hold [the grant that was asked for](#giving-and-taking-back-a-grant), and no other grant has changed |
| `install_undone` | If one of them fails, the monitor’s calls to undo the install always work, and the slots show the grants that they showed before |
| `revoke_as_assumed` | The two calls that end a grant always work. Then the holder’s two slots and the monitor’s own copy are empty, and no other grant has changed |
| `narrow_as_assumed`, `cut_off_as_assumed` | If each call works, the grant has the rights that were asked for. If one fails, it has at most those. No other grant changes |
| `domain_gains_nothing` | Until the monitor changes a slot, a domain that gets grants [gains no capability](#what-a-domain-can-do-between-requests) |
| `domain_request` | One request of such a domain adds at most one message, with the badge of a capability that it may send with, or takes at most one, from an endpoint that it may read |
| `reads_only_its_pages`, `read_needs_right` | What a program does depends only on its registers and on memory that it has the right to read |
| `domain_learns` | After any step of an untrusted party, whichever it is, [five cases](#what-a-program-learns-from-sel4) cover what a domain’s thread finds in its registers |
| `interrupt_silent`, `interrupt_keeps_memory` | An interrupt changes no capability, no waiting message and no memory |
| `only_the_supervisor_sends` | If only the supervisor can send to the monitor’s endpoint at the start, nobody else ever can |
| `revoke_step` | When seL4 answers 0 to the call to revoke, nothing derived from the monitor’s copy is left. If an interrupt stops the call halfway, the monitor’s thread makes the same call again |
| `grants_witness` | The example state meets the conditions of `install_as_assumed` just before the first call of an install |
| `described_start_on_plan` | If the kernel’s state at the start is [as the image’s description says](#the-monitors-slots-at-the-start), the slots fit the plan. This holds for every description that passes a check, `layout_fits` |
| `agent_start_on_plan`, `agent_image_keeps_plan` | The description of the image that runs an agent passes it. So in that image the slots fit the plan from the start, through the calls that `start.c` makes, and over any run after that |
| `as_described_witness`, `described_start_witness` | The example state is as a small description says, and meets the other conditions of `described_start_on_plan` |
| `kernel_invariants_from_boot` | The kernel’s invariants hold after [any steps at all](#from-boot), such as those of the loader, if they held when the kernel started its first thread |
| `described_set_apart`, `described_may_run` | If the state is as the image’s description says, the [plain conditions](#plain-conditions) hold for every domain, and so do the three rules. This holds for every description that passes a check, `layout_apart` |
| `request_run_is_planned` | [No virtual processor is active](#from-boot) while the monitor runs, if its thread has none at the start. So the theorems about runs need not assume it at each call |
| `agent_image_from_boot` | The main result for the image that runs an agent: if start-up leaves the state that the description says, then the three rules hold and the monitor’s slots fit the plan over any run after that |
| `from_boot_witness` | The example state meets the conditions of `agent_image_from_boot`, for a smaller description |
| `agent_at_work_invs` | The kernel’s own invariants hold in an [example state with an agent](#an-example-with-an-agent) |
| `agent_at_work_set_apart` | So do the plain conditions, for the agent |
| `monitor_entry_witness` | The same state meets the conditions on the monitor’s entries for an interrupt, a yield and a reply. `monitor_call_witness` covers the other calls |
| `on_plan_witness`, `planned_run_witness` | The same state meets the starting conditions of `planned_run_keeps_plan` |
| `monitor_bounds_witness` | The same state meets the starting conditions of the two theorems about runs above |
| `monitor_call_witness` | For each kind of call on the list, there is a state in which [the monitor runs and is about to make that call](#an-example-in-which-the-monitor-makes-a-call), and which meets every condition on the monitor’s turn |
| `suspend_step` | One of these calls followed to its end: the monitor suspends the agent, the kernel can carry this out, and then [the agent is stopped](#an-example-in-which-the-monitor-makes-a-call) |
| `suspend_witness` | A state meets every condition of `suspend_stops`, and the call has a result there. The agent can run before it, and is stopped after it |
| `stopped_run_witness` | The state after `suspend_step` meets the starting conditions of `stopped_until_resumed` |
| `may_enter_witness`, `may_run_witness`, `may_go_on_witness` | So the conditions of the theorems about untrusted parties can hold together: the example meets them, for any system call, fault or interrupt |

`kernel_entry_integrity` holds for every state that satisfies `may_enter`: the kernel’s own invariants, the three rules, and that nobody controls the scheduler’s domains. `may_run` is the same for a set of untrusted parties. It adds that any party may run in any scheduler domain, because the sandbox uses only one.

## A whole run

`untrusted_step` is one step of the machine that l4v defines on top of the kernel’s specification (`ADT_A`). The machine enters the kernel, lets the current program compute, or waits for an interrupt. A run is any number of these steps. It stops when a party outside `untrusted` gets the processor, so it covers what happens between two turns of the monitor. `system_run_keeps_rules` goes on through the [monitor’s turns](#the-monitors-own-calls). An interrupt may arrive at any step.

A program’s step can be anything. It may set its registers to any values, and write any values to the pages that its page tables make writable. No assumption is made about the program, which can be a different one at every step.

The theorems about runs take over what this machine says about hardware:

* Programs reach memory only through the page tables in the kernel’s state. An address translation that the processor still has cached, but that the tables no longer hold, does not exist in the machine.
* Devices do not write to memory by themselves (no DMA).
* Only ordinary memory is compared, not the registers of devices.

## The monitor’s own calls

l4v’s integrity theorem needs a policy in which the current party controls nobody else, so it does not cover the monitor. `monitor_entry_keeps_rules` is proved from l4v’s lemmas about single operations instead. It uses one fixed policy, `harmless`, that says the same as the three rules.

`may_do` lists what the monitor may enter the kernel for. This is every kind of call in [`platform_sel4.c`](../../sandbox/monitor/src/platform_sel4.c), [`serve.c`](../../sandbox/monitor/src/serve.c) and [`start.c`](../../sandbox/system/src/start.c):

| Call | Condition |
| --- | --- |
| Copy or mint a capability | It is to an endpoint or notification that is a channel, without the grant right, and comes from a slot that no untrusted party owns |
| Delete or revoke a capability | It is to an endpoint or notification, or the slot is empty |
| Suspend or resume a thread | The thread belongs to an untrusted party |
| Read the registers of a thread | It does not suspend the thread |
| Map or unmap a page | The capability to the page is in a slot that no untrusted party owns |
| Set a priority, signal, or yield | None |
| Wait for a request | On a channel, with a capability that has no grant right |
| Reply | The reply capability has no grant right |
| Interrupt, at any time | None. It may also cut a revocation short |

A channel is a trusted party that does not hold the grant right to itself, such as an endpoint. Three more conditions apply to every entry. The rules and the kernel’s invariants hold before it (`may_run`), the addresses that the monitor uses lead to capabilities (`finds_capabilities`), and no virtual processor is active (`no_vcpu_active`). The theorem is about the monitor as the kernel sees it. The next section connects it to the C code.

## From the C code’s calls to the kernel’s requests

[`proofs/calls/`](../calls/README.md) proves that the C code makes only the calls on a list, `listed`. The list names slots and C arguments. `listed_call_may_do` proves that each of these calls is one that `may_do` allows. It follows the call through l4v’s model of the kernel: reading the message from the registers and the message buffer, finding each capability in the monitor’s CSpace, and decoding the request. This also shows that `finds_capabilities` holds. The conditions are:

| Condition | Meaning | Support |
| --- | --- | --- |
| `carries c` | The monitor’s registers and message buffer hold the message `sends c`: the capability’s address, the kind of request and the arguments, in the places where the kernel looks for them. A yield has no message | seL4’s own library (libsel4) puts them there. [Proved from its C code](#the-message-of-each-call), if the kernel starts from the registers and memory that the library leaves |
| `follows_plan` | The monitor’s CSpace is one CNode with a zero guard. Each slot holds the kind of capability that the plan `slot_use` gives it: a thread of an untrusted party, a CNode, a channel, a page, and so on. A slot for grants in a domain’s CNode is empty, or holds a capability to an endpoint or notification | [Proved for the start](#the-monitors-slots-at-the-start), if the loader does what the description says. That it stays so is [proved](#the-monitors-slots-over-a-whole-run) |
| `alone` | No other thread belongs to the monitor’s party | The monitor has one thread. That it stays so is proved with the slots |
| `authority aag st ⊆ harmless …` | The three rules | Part of `may_run` |

The conditions are about the state at the moment of the call. `listed_run_keeps_rules` asks for them at every entry of the monitor in a run. `planned_run_keeps_plan` asks only for `carries` at every entry, and for the plan at the start.

### The monitor’s slots over a whole run

The monitor’s own calls change its spare slots, the slots for grants in the domains’ CNodes, and which address a page is mapped at. `planned_run_keeps_plan` proves that the plan survives this, and whatever the untrusted parties do between the monitor’s turns. It needs more than `follows_plan` at the start, because a call may also delete capabilities elsewhere: revoking a slot deletes everything derived from it. The whole condition is `on_plan`:

| Condition | Meaning | Support |
| --- | --- | --- |
| `slots_planned` | `follows_plan`, for the monitor’s thread instead of the thread that runs | [Follows from the description](#the-monitors-slots-at-the-start) |
| `one_thread` | The monitor’s party has one thread, and so has each domain that gets grants. The monitor’s party is not untrusted, and those domains are | The same |
| `only_channels` | The CNodes of a domain that gets grants hold only endpoints without the grant right, and notifications. So neither a CNode nor a thread that the domain could change is within its reach | The same |
| `apart` | No endpoint or notification that the plan needs was derived from a slot that is spare, belongs to a thread, or belongs to an untrusted party | The same. The loader makes every capability from its own |

At each entry of the monitor, three things are still assumed: `carries`, which [follows from the library’s C code](#the-message-of-each-call), that the thread that runs is the monitor’s, and `no_vcpu_active`, which [follows from the state at the start](#from-boot).

The theorem allows for untrusted parties and the monitor, and nobody else. In the images that test the sandbox, the supervisor or the scenario’s driver also holds capabilities to other domains’ CNodes or threads, so that it can run its tests. The plan does not allow that, so those images are not covered. In the image that runs an agent, nobody but the monitor has them.

### What the monitor’s calls change

`run_memory_unchanged` and `run_capabilities_unchanged` stop when the monitor gets the processor. `planned_run_memory_unchanged` and `planned_run_capabilities_unchanged` go on through its turns. They are about a run of the monitor and a set `R` of untrusted parties. `R` can be one domain, all of them, or none. The other untrusted parties exist but do not run. Both need the conditions of `planned_run_keeps_plan`.

**Memory** at an address stays the same if all of this holds at the start:

* It does not belong to a party in `R`, to the monitor, or to the owner of the monitor’s CNode, and none of these has the right to write to it (`out_of_reach`). A right to write comes from a mapping or from a capability to a page. So a buffer that the monitor holds a capability to is not covered. A page of another domain is, if only that domain can write to it.
* It is in no thread’s message buffer. The kernel writes there when it passes on a message.
* The monitor’s page tables lead only to its own page tables, and its thread has no virtual processor (`own_mappings`). The first part is about the monitor’s own program, which can write to whatever its tables map.

**Capabilities.** The slots that the monitor refills are its spare ones and those for grants in a domain’s CNode (`changing_slot`). Any other slot of a CNode whose owner is not in `R` keeps its capability, and stays empty if it was empty. There are three exceptions (`settled`):

* A capability to a page may note another address at which the page is mapped. The page, the rights and the size stay the same.
* A reply capability may be used up.
* A capability to an endpoint or notification may be deleted, unless it is one that the plan needs. Revoking a spare slot deletes whatever was derived from it.

The slots inside threads are not covered, except by `planned_run_keeps_plan`.

### Suspending and resuming a domain

The confidentiality theorem about the C code, `THM-17`, takes the effect of each platform call as given. `Agentic_Suspend.thy` proves it of seL4’s abstract specification for two of them, `suspend` and `resume`. The conditions are that the monitor runs, that its registers hold the call (`carries`), and that its slots fit the plan (`on_plan`).

| What `Agentic_C_Plat.thy` says | What is proved |
| --- | --- |
| Suspending a domain changes `plat_running` for that domain to false, and for no other | `suspend_as_assumed`. A domain runs if its thread is not in the state `Inactive` |
| Suspending never fails (`plat_can_stop`) | The kernel’s answer is always 0, which is `seL4_NoError`, whatever the domain was doing (`suspend_stops`). The [C code](../calls/README.md#what-is-proved) turns this into true (`suspend_tells_core`) |
| It stays that way until the monitor resumes the domain | `stopped_until_resumed`. The run can have any number of steps, and the monitor may make every other call on the list, including resuming other domains |

These parts of the definitions need care:

* **A domain can also stop by itself.** The kernel stops a thread that faults when nobody handles its faults, or that makes a call with a capability that allows no answer. The definitions still count such a domain as running. So only one direction holds over a run: a domain that `plat_running` says is stopped is stopped.
* **A message that waits.** If the domain was waiting to send to a server, suspending takes it out of the endpoint’s queue (`stopped_waits_nowhere`). `plat_do_suspend` leaves `plat_queue` as it is. This fits if the queue is read as the messages that will still arrive, because the domain [makes the same call again](#a-call-that-is-made-again) once it is resumed. The reading itself is not proved.
* **Memory and capabilities.** The theorems [above](#what-the-monitors-calls-change) cover both, for all of the monitor’s calls. They are not put into the words of `plat_access`, `plat_contents` and `plat_caps`.

The theorems are about every result that the specification allows. That a call has one is shown for one state only (`suspend_witness`), and not in general.

### Giving and taking back a grant

A grant of a tool takes three slots. The monitor mints its own copy of the endpoint’s capability, with the badge, into a spare slot. From this middle copy it fills up to two slots of the holder: one that can call, and one that can only send. `Agentic_Grants.thy` proves what the monitor’s calls do to these slots, by seL4’s abstract specification. `in_place` says that the slots show the grants `caps`, which are the grants of tools in `plat_caps`. Its conditions on the state are those of `library_run_keeps_plan`, and that the slots for grants are derived from nothing that an untrusted party holds.

| What `Agentic_C_Plat.thy` says | What is proved |
| --- | --- |
| `plat_do_install` puts the object, rights and badge into the holder’s slot | `install_as_assumed` |
| A failed install leaves the slot as it was | `install_undone`. The grants are the ones from before, and the middle slot is spare again |
| `plat_do_revoke` empties the slot | `revoke_as_assumed` |
| `plat_do_set_rights` changes only the rights, for `narrow` and `cut_off` | `narrow_as_assumed` and `cut_off_as_assumed` |
| A failed `narrow` or `cut_off` leaves no new right (`plat_less_cap`) | The same two theorems. The rights left are among those asked for, and the core asks only for rights that the grant has |

The lists of calls are in [`Agentic_Kernel_Calls.thy`](../calls/Agentic_Kernel_Calls.thy), and [`proofs/calls/`](../calls/README.md#what-is-proved) proves that the C code makes them. Between two calls, and while a call is interrupted, untrusted programs may run and do anything that they can ask the kernel for.

The proofs also settle some questions about these definitions:

* **An install can always be undone.** `platform_sel4.c` stops the holder for good if it can’t undo a failed install (`never_resume`), and `Agentic_C_Plat.thy` leaves this case out. It cannot arise: seL4 never refuses the call to revoke or to delete the monitor’s own copy. So the definition is right as it stands, and the C code is only being careful.
* **`revoke` cannot fail either**, for the same reason. The definition allows a failure, which does no harm.
* **The kernel’s record leaves out the read right.** The monitor never gives it, and refuses an `install` that asks for it. `in_place` therefore says nothing about that bit of the rights.

As with suspension, the theorems are about every result that the specification allows, and not about whether a call has one. They are about grants of tools. A grant of a store is [memory](#mapping-unmapping-and-wiping-memory).

### Mapping, unmapping and wiping memory

A buffer or a store is one page of 4 KiB. For each domain that may get it, the loader puts a capability to the page into one of the monitor’s slots. The monitor maps the page into the domain’s address space, maps it again with other rights, or unmaps it, with one call each. `Agentic_Memory.thy` proves what these calls do, by seL4’s abstract specification.

`pages_in_place g access` says that the kernel’s page tables show the access `access`. This is `plat_access`, for the pages and domains in the plan. If the access is 0, no address of the domain leads to the page. If not, the page is at the address that the plan gives and nowhere else, with exactly those rights (`access_exact`). The conditions on the state are those of `library_run_keeps_plan`.

| What `Agentic_C_Plat.thy` says | What is proved |
| --- | --- |
| `plat_do_map` gives the domain exactly the rights that the core asked for, and changes no other access | `map_as_assumed` |
| `plat_do_unmap` takes all access away, and changes no other access | `unmap_as_assumed` |
| A call that fails leaves no new access (`plat_less_access`) | `map_as_assumed`: if the kernel refuses to map, the access stays as it was. `unmap_as_assumed`: it never refuses to unmap |
| The access stays until the monitor maps or unmaps again | `access_lasts`. The run can have any number of steps. The monitor may make every other call on the list, and the other parties can do anything that they can ask the kernel for |
| `plat_do_wipe` empties the page | `wipe_seen_everywhere`: if every byte of the page is zero in memory, every address of a domain that leads to the page reads zero. The [C proof](../calls/README.md#what-is-proved) shows that the monitor writes zero to every byte of it (`wipe_fills_page`) |

`program_access` says the same as `access_exact` with l4v’s `ptable_lift` and `ptable_rights`. l4v’s machine uses these to decide what a program can read and write.

A domain can have several grants of one store. The C code maps the union of the rights of those that are live, and [`proofs/calls/`](../calls/README.md#what-is-proved) proves that. With `map_as_assumed`, the domain has exactly the rights of its live grants.

`memory_witness` shows that the conditions can hold together, for a monitor that is about to map a page of a tool for the agent.

What this rests on:

* **The processor sees the page tables as they are.** l4v’s abstract specification has page tables and memory, but no TLB and no caches. In it, the operations that clear them do nothing that a theorem could speak of. The specification does say that the kernel makes them: after it changes a table entry it cleans that entry from the cache, and it clears the TLB for the address if there was an entry before. That these operations work on the processor, so that no domain goes on using an old entry, is assumed.
* **The caches agree about a page.** The monitor’s view and all mappings of the page are cacheable, and the processor keeps such mappings of one page coherent. So a domain reads the zeros that the monitor wrote. This is assumed, from Arm’s manual.
* **The plan is right about pages.** Different objects have different pages, and a domain has at most one object at each address. Each capability in a frame slot leads to the page of that object. These are conditions of the theorems, in `pages_planned` and `pages_in_place`.
* **The monitor’s own mapping of a page leads to that page.** The C proof is about the monitor’s addresses, and the kernel proof about the page. The loader sets up this mapping, and no proof connects the two.
* **The theorems about whole runs.** `access_lasts` builds on `planned_run_keeps_plan` and on the integrity theorem, with the assumptions of both ([#90](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/90)).

A buffer that a server reads through a device’s DMA is not covered, because l4v’s model of the kernel has no DMA. The sandbox gives no device to a domain with grants.

If taking back one grant of a store leaves others, the monitor maps the page again with the rights that are left. The definitions allow the kernel to refuse this. The domain then keeps the access that it had, and the core is told that the call failed and leaves the domain suspended.

### A call that is made again

If a domain is suspended while its call waits, it makes the same call again once it is resumed. `Agentic_C_Plat.thy` leaves this out. `Agentic_Call_Again.thy` proves that the kernel does it, for the functions of the abstract specification:

| Theorem | Meaning |
| --- | --- |
| `suspending_keeps_the_call`, `resuming_keeps_the_call` | Suspending a thread that waits, and resuming it, changes none of its registers |
| `call_made_again` | When the thread runs again, its program counter is back at the instruction that made the call. All other registers still hold the message |

So a server can receive a request twice. The model has each request once, and what bridges the two is the [request number](../../docs/spec/sandbox.md#calls-that-are-repeated): a server that sees a number again sends the old reply and does nothing else. The number is in a message register, so by these theorems it is the same in both calls. That the servers’ C code handles numbers in this way is tested, and not proved.

### What a domain can do between requests

[`Agentic_C_Outside.thy`](../refinement/README.md#between-requests) says what agents and tool servers can do between two requests to the monitor, and `THM-11`, `THM-16`, `THM-17` and `THM-18` rest on it. `Agentic_Domains.thy` proves the parts of this that are about seL4. The conditions on the state are those of `planned_run_keeps_plan`.

| What the model assumes | What is proved | Theorem |
| --- | --- | --- |
| A domain reaches objects only through slots that the monitor filled (`c_slot`) | Every message, signal or wait that a domain asks for uses a capability in its own CNode. While the monitor changes no slot, a domain that gets grants gains no capability, whatever it and every other untrusted party do. So it cannot copy one, or pass one on to another such domain | `own_asks`, `domain_request`, `domain_gains_nothing` |
| Using a slot needs the right for it, and a message carries the badge of the capability (`dom_does`) | One request of such a domain changes the messages that wait at endpoints in at most one of two ways. It adds one message of its own at the end of a queue, with the badge of a capability that it holds with the write right. Or it takes the first message of a queue, through a capability with the read right. A thread that waited at an endpoint and is woken gets the badge of a capability that the domain holds with the write right | `domain_request` |
| A domain reads only what it has the right to read (`dom_does`) | What a program does next depends only on its registers and on the memory that its page tables let it read. All of that memory is its own, or it has the read right there. No run of untrusted parties adds a read right | `reads_only_its_pages`, `read_needs_right`, `run_lacks` |
| Any other step changes nothing (`c_silent`) | An interrupt, with the change of thread that can follow it, leaves every capability, waiting message and byte of memory as it was. It can signal, which may wake a thread that waited at an endpoint. That thread then has the badge of the interrupt’s own capability | `interrupt_silent`, `interrupt_keeps_memory` |
| Only the supervisor sends requests | If nobody but the supervisor can send to the monitor’s endpoint at the start, this stays so over any run of untrusted parties and the monitor, with every call that the monitor makes. Then nobody else has a message waiting there either | `only_the_supervisor_sends` |

`domains_witness` shows that the example state meets the conditions on the state in `domain_gains_nothing`, `domain_request` and `only_the_supervisor_sends`.

These parts are still assumed, for the reasons given:

* **Which domains the first two rows cover.** They are about domains whose CNode the monitor fills with grants, which in the agent’s image is the agent’s own domain. Tool servers get no grants. Their capabilities are what the image’s description gives them, and some hold a CNode of their own, in which they can move capabilities around. The model lets a tool server take, answer and write whatever its tool serves, so it needs no limit on slots.
* **Who can send at the start.** The image’s description gives the capability to send to the monitor’s endpoint to the supervisor alone, and the monitor’s own capability to it can only receive. That the loader follows the description is [assumed](#what-is-not-proved). `only_the_supervisor_sends` needs the endpoint to have a party of its own, which is a choice of labels and not a condition on the system.
* **A message without an answer through a `call` slot.** A holder of `call` alone has a capability that can write, so it can also send one way. `dom_does` refuses this. It is no more than a call whose answer never comes, which the model allows, since a server may never answer. The server cannot tell the two apart.
* **What a call to the kernel tells a domain** besides messages and badges. An error, for example, can say that a slot is empty. `dom_does` gives a domain its own slots, so this adds nothing about its own CNode. What the answers can be is [proved](#what-a-program-learns-from-sel4), and so is that [the domain’s own slots decide between them](#the-same-answer-in-two-runs). Timing is out of scope.
* **No domain has a virtual processor** (`no_vcpu_active`). The descriptions create none. For the monitor this [follows from the start](#from-boot), but the theorems about interrupts need it for whichever thread runs.
* **When a message leaves a queue.** In the model, taking a message and answering it are separate steps of the server. In seL4 a server can answer one call and wait for the next in one request. `domain_request` covers both parts of it, and the model takes two steps.

#### Messages and grants

`Agentic_Domain_Shows.thy` says the same about messages in the words of the C proof. `domain_changes`, in [`Agentic_Kernel_View.thy`](../theories/Agentic_Kernel_View.thy), lists what one action of a domain can change: nothing, the contents of a buffer or store, or one more message for a tool. A message needs a grant of that tool with the right for it, and carries the badge of that grant. Both sessions import this definition:

| Session | What is proved | Theorem |
| --- | --- | --- |
| `proofs/refinement/` | A domain in the C proof makes only these changes, and only while it runs. For each of them there is a program that makes it | `c_domain_changes`, `c_domain_can` |
| Here | Every message that waits at a tool’s endpoint is one that the core knows of (`shows_messages`). After any step of an untrusted party this still holds, once the core’s record has changed as `domain_changes` allows for the domain that has the processor. The same holds over any number of such steps | `domain_changes_follow`, `domain_changes_run` |

So seL4 lets a domain leave no message that the C proof does not allow for. `queued_step` is the main step: while a message waits, nobody changes it, although seL4 keeps it only in the sender’s registers.

`shows_messages` includes two conditions on the start, which no such step changes. A domain has a capability to send to a tool only in its slots for grants (`only_by_grant`), and no other untrusted party can send to a tool (`others_cannot_send`). `domain_changes_witness` shows that the example state meets the conditions.

`waits_answer` says whether the sender waits for a reply that a server is able to give. If it does, the core lists the message as a call in progress. If not, the message may be in either list, because a domain that may only call can also send without waiting.

**The monitor’s own steps add no message.** These theorems are about `shows_messages` too:

| Theorem | What is proved |
| --- | --- |
| `quiet_step_follows` | A step of the monitor that changes no slot leaves the core’s record right |
| `tool_run_messages` | The same for any number of the monitor’s calls that give, narrow or take back a grant of a tool, one after the other. No message appears or changes, and the two conditions on who can send stay true |
| `planned_entry_queued` | For every call on the monitor’s list and every thread: a message that waits after the call waited before it, with the same badge and text |

A call can remove a message. Suspending a domain, for example, removes the message that it waits to send. The core’s record may then list a message that is gone, which `shows_messages` permits.

`tool_run_messages` has no steps of a domain between the calls. A domain that runs in the middle of an install could send with the new capability before the core has recorded the grant. In the agent’s image every domain has a lower priority than the monitor, so none runs then.

These parts are not covered:

* **What a server does with a message**, which is under [tool servers](#tool-servers).
* **The contents of buffers and stores**, which are the next section.

#### What a domain writes to shared memory

`Agentic_Programs_Show.thy` adds the contents of the shared pages. It is about one step while a domain has the processor. In that step its own program runs, or it enters the kernel, or an interrupt arrives:

| Theorem | What is proved |
| --- | --- |
| `domain_entry_calm` | No request to the kernel, and no fault, changes a page that holds no thread’s message buffer. The kernel writes to memory only when it passes on a message |
| `domain_step_pages` | If a shared page changes, the domain’s own program wrote to it. The page is shared with that domain, and it may write there at that moment |
| `domain_step_changes` | After the step, the state again shows all that the core knows of tools, messages and memory (`shows_all`), once the core’s record has changed as `domain_changes` allows for this domain |
| `domain_step_in_pieces` | One step of l4v’s model can write to every page that the program may write to. It is a run of steps that write to one shared page each |
| `domain_run_changes` | So the change over any number of steps, by any of the domains, is one that a number of `domain_changes` make |
| `domains_do_all` | Each step of a domain that writes to at most one shared page is one of the events that [`programs_follow`](../../docs/spec/proofs.md#the-c-monitor-and-the-kernel-together-thm-18) is about |
| `programs_witness` | The example state meets the conditions, and the agent can take a step from it. The agent has no access to the buffer there, so the example has no write in it |

These parts are assumed:

* **The core maps a buffer for writing only while the domain has a grant with that right** (`buffers_by_grant`). This is about the core’s own record, and not about seL4. The C proof keeps it: [its relation](../refinement/proof/Agentic_C_Relation.thy) between the table and the platform says that a domain’s access to a buffer is the rights of its live grants together (`c_memory_rights`), whenever the monitor waits for a request. [`proofs/joined/`](../joined/README.md#what-programs-do-on-sel4) now proves it for every state that a run can reach (`buffers_only_by_grant`). It is an assumption only of the theorems here.
* **No address of a party leads to a shared page that is not shared with it** (`unshared`). This is part of what `memory_follows` says of a state. The monitor’s calls and the programs keep it, so it is an assumption about the start alone. The image’s description gives a party no other mapping of these pages.
* **No domain has a virtual processor**, as above.

#### What a program learns from seL4

The sections above are about what a program changes. `Agentic_Kernel_Tells.thy` and `Agentic_Program_Learns.thy` are about what it finds. A program can learn something in two ways: from memory that it can read, and from its registers, where the kernel puts its answers.

seL4 has a confidentiality theorem of its own (the l4v session `InfoFlow`). It does not apply here. It needs a fixed schedule of time slices for separate domains of the kernel, and a policy that never changes. Our system has one such domain, and the monitor changes the policy while it runs.

`domain_learns` is about any step that an untrusted party takes while no virtual processor is active. For the thread of each domain, one of these cases holds:

| Case | What the thread finds in its registers |
| --- | --- |
| `same` | What was there before. At most, the kernel has set the address where the thread goes on to the address of its own request, so that it makes the request again |
| `waited` | The thread was waiting for a message, a signal or an answer. The theorem says nothing more about this case |
| `asked` | The thread made a request itself, and has the kernel’s answer. The next table says what it can be |
| `computed` | Its own program computed. What it can compute depends only on its registers and on the memory that it can read (`program_step_same`) |
| `checked` | The processor looked for an interrupt during the thread’s turn. The theorem says nothing here, because of [a gap in l4v’s model](#a-gap-in-the-model-of-interrupts) |

So a step of one party tells another party’s thread nothing through its registers, unless that thread was waiting. This also holds for the kernel’s own work after a request.

`request_tells` says what a domain’s own request can bring:

| Answer | When | What changes |
| --- | --- | --- |
| None | Any request | Nothing. If the thread now waits, the answer comes later |
| Accepted | The thread called a notification that it may signal | The registers for a message say “no error”, and are the same each time |
| Refused | The thread called with a capability that it cannot send with, such as an empty slot | The registers for a message say “invalid capability”, and are the same each time |
| A message | The request was to receive, and the thread holds a capability that it may receive with | Only the registers for a message and its badge |

| Theorem | What is proved |
| --- | --- |
| `others_tell_nothing` | What seL4’s integrity theorem allows one party to do to another’s thread leaves its registers alone, unless it waits |
| `invocation_tells`, `wait_brings`, `request_tells` | The kernel’s answer to a request, as in the table |
| `interrupt_tells` | An interrupt tells a thread nothing, unless it waits |
| `program_step_same` | If a program finds the same in two states (`same_sight`), then whatever it can do in one, it can do in the other, and it finds the same again afterwards |
| `looks_the_same` | Two states look the same to a domain if its address space and private memory are the same (`own_same`), and so is each shared page that the monitor lets it read |
| `domain_learns_witness` | The example state meets the conditions of `domain_learns`, and there is such a step |

[`proofs/joined/`](../joined/README.md#what-programs-learn-from-sel4) uses the last two rows about memory to compare two runs with different secrets.

##### The same answer in two runs

`Agentic_Programs_Alike.thy` and `Agentic_Same_Answers.thy` compare two states of seL4, each from a run of its own. `alike d` says that the domain `d` has the same to itself in both: its registers, its address space, and all memory it can read that is not a shared page. The registers may differ in where the program goes on, because the kernel moves that.

| Theorem | What is proved |
| --- | --- |
| `same_program_step` | The same program does the same in both, if it finds the same on the shared pages |
| `others_keep_alike` | A step of another party leaves the domain what it has to itself, whatever that party does. The domain must not be waiting, and no other party may own its private memory or be allowed to write to it (`own_apart`) |
| `request_exact` | The kernel’s answer to a request, as a function of the thread’s registers, its capabilities and its message buffer. The thread must not wait for a message |
| `same_request_alike` | So a domain that asks the same in both states, with the same capabilities and message buffer (`holds_same`), has the same to itself afterwards |

`same_request_alike` assumes `own_kept`: entering the kernel leaves the domain’s message buffer and devices as they were. seL4’s integrity theorem allows a domain’s own step to change them, so this does not follow from it.

##### A gap in the model of interrupts

l4v describes a processor that looks for an interrupt by the set `check_active_irq_A`, which is `{((tc, s), (irq, (tc, s'))). …}`. The name `tc` stands for the thread’s registers and occurs twice. The second hides the first, so the set does not say that the registers stay the same. It allows them to become anything. `irq_check_leaves_open` proves this.

A real processor keeps the registers, and we assume that it does. But it follows neither from l4v’s model nor from any theorem here. The integrity theorems are not affected, because they are about memory, capabilities and other parties’ threads.

##### What this leaves out

* **What a waiting thread is told.** That a message has the sender’s words and the right badge is the subject of [messages and grants](#messages-and-grants) and of the tool servers. No theorem says that a waiting thread gets nothing besides that.
* **The monitor’s own steps.** `domain_learns` is about untrusted parties. When the monitor suspends or resumes a domain, that thread may be made to repeat its request, and a program could notice.
* **Time.** How long something takes, and when a thread gets its turn, can tell a program something. seL4’s abstract specification has no clock time.
* **Other ways to look into the processor**, such as caches. The specification has none.

### What seL4 shows the monitor

`Agentic_Kernel_Shows.thy` puts these results into the form that the confidentiality theorem for the C monitor and the kernel needs ([`THM-18`](../../docs/spec/proofs.md#the-c-monitor-and-the-kernel-together-thm-18)). The definitions are in [`Agentic_Kernel_View.thy`](../theories/Agentic_Kernel_View.thy), which both sessions import. `sel4` is the kernel made from l4v’s specification, with the monitor’s calls for each platform call.

| Theorem | What is proved |
| --- | --- |
| `sel4_stops_follow` | A domain that the core has stopped is stopped, after any platform calls and whatever untrusted programs do |
| `sel4_tools_follow` | The holders’ slots show exactly the grants of tools that the core has recorded. This assumes `memory_keeps_tools`: calls about memory leave those slots alone. `sel4_memory` below meets it |
| `sel4_kernel_witness` | The example state fits what the core is told, and a call that suspends the agent starts from it and stops it |

What `sel4` shows of memory, messages and programs is left open, as parameters. They can be anything in these theorems.

`Agentic_Memory_Shows.thy` fixes the ones about memory. `sel4_memory` is `sel4` with the calls that [map, unmap and wipe](#mapping-unmapping-and-wiping-memory). Its state also has the monitor’s table of grants of stores (`stored`), because the monitor maps the union of their rights.

| Theorem | What is proved |
| --- | --- |
| `sel4_memory_stops_follow`, `sel4_memory_tools_follow` | The two results above also hold for `sel4_memory`, and `memory_keeps_tools` is no longer an assumption |
| `sel4_memory_follows` | Each domain can reach exactly the shared pages that the core has recorded, with those rights. For a store these are the rights of its live grants together. This holds after any platform call, and untrusted programs cannot change it |
| `sel4_contents_follow` | A wipe empties the page, and no other platform call changes a shared page. This assumes `asking_keeps_contents`: while the monitor asks a server to drop a message, the shared pages stay as they were. `sel4_served` [below](#tool-servers) meets it |
| `sel4_memory_witness` | The conditions can hold together, in a state from which the monitor suspends the agent |

These are part of the definition of `sel4_memory`, and so are assumed of the real system:

* **No other program runs during a platform call**, except while the monitor asks a server. The monitor has the [highest priority](../../docs/spec/sandbox.md) on the only core.
* **The monitor’s own program writes to a shared page only to wipe it.** The [C proof](../calls/README.md#what-is-proved) shows this for the monitor’s addresses.
* **The core asks for `write` only where the monitor’s capability to the page allows it.** The C code does not check. The kernel would then map the page to be read only, so the domain would get less than recorded, and not more.
* **No thread has its message buffer in a shared page, and the monitor’s page tables lead only to its own.** This is part of what a state has to show (`hidden`). The platform calls keep it, and so do the [domains](#what-a-domain-writes-to-shared-memory). For the servers it is [assumed](#tool-servers).
* **What the core records for a server’s own access** and for other pairs outside `shared` is not compared with the kernel.

#### Tool servers

`Agentic_Servers_Show.thy` adds the tool servers and what programs were told. Its kernel is `sel4_served`. A state of it also lists the calls that each server has taken from the kernel and not answered (the server’s desk), as the table in [`dispatch.c`](../../sandbox/tools/common/dispatch.c) does. It meets all six conditions of `THM-18`:

| Theorem | What is proved |
| --- | --- |
| `served_stops_follow`, `served_tools_follow`, `served_memory_follows` | The first three results above also hold for `sel4_served` |
| `served_contents_follow` | So does the fourth, and `asking_keeps_contents` is no longer an assumption (`asked_server_keeps_contents`) |
| `served_messages_follow` | After any platform call, every message that waits in the kernel or lies on a server’s desk is one that the core knows of. That includes the call that asks a server to drop the messages of a client |
| `served_changes_follow` | Each step between two calls changes what the state shows as its event says. The monitor’s own steps change nothing (`monitor_between_calls`), and a server’s steps do what `server_effect` in [`Agentic_Kernel_View.thy`](../theories/Agentic_Kernel_View.thy) says (`server_step_follows`). [`Agentic_C_Servers.thy`](../refinement/proof/Agentic_C_Servers.thy) turns this into `programs_follow` |
| `server_step_covered` | Every step of a server that changes at most one shared page is one of those events. So a compromised server is covered too |
| `server_step_in_pieces` | A step in which the server’s program writes to several of its buffers is a run of steps that change one page each |
| `sel4_served_witness` | The example state meets the conditions, and the monitor suspends the agent from it. The example has no tool server |

The condition is an inclusion: the core may list messages that are gone. A server can receive a call and answer it much later. The core has it listed as a call in progress all the time, so receiving it is no event.

These are part of the definition of `sel4_served`, and so are assumed of the real system:

* **When a server says that it has dropped a client’s calls, it has** (`dropped`). [`proofs/calls/`](../calls/README.md#the-tool-servers) proves it from the C code, for the shared code and for every server. For the images with TLS, the part that closes the connection is only tested. A server that lies still learns nothing new: see [servers that remember](../../docs/spec/proofs.md#servers-that-remember-and-sanitisers-that-count).
* **No message with the client’s badge waits in the kernel when a server is asked** (`none_waits`). The core asks only after it has suspended the client, and a suspended thread waits for nothing.
* **A server that cleans up writes to no shared page, and no agent runs meanwhile** (`serving_step`). The servers have a higher priority than the agents. For a server with a buffer this is a condition on its code.
* **A server’s request to the kernel changes at most one shared page** (`server_writes`). The kernel writes to memory only when it passes on a message. For the requests of agents this is proved (`domain_entry_calm`).
* **A server’s step moves no thread’s message buffer** (`auth_ipc_buffers`). No server has a capability to a thread, so none can ask the kernel for that.
* **Once a server has handled a message with a badge, no other message with that badge waits** (`handled`). The core gives each badge to one domain, and each domain has one thread.
* **What a program was told is what the event says.** This is the meaning of an event, and not a fact about seL4. What seL4 lets a program see is [above](#what-a-domain-can-do-between-requests).
* **Which pages a server can write to.** The C proof lets a server fill only its own buffers (`c_fills`), and the image’s description maps no other shared page for it. No theorem here says that a server cannot write elsewhere.

### The monitor’s slots at the start

The capDL loader makes the first state, from a description that lists what every slot holds. `described_start_on_plan` proves that `on_plan` holds in a state that is as described, if the description passes the check `layout_fits`. The check compares the description with the plan, which is what `start.c` tells the monitor about its slots. Both come from [`agent.py`](../../sandbox/system/capdl/agent.py), and [`layout.py`](../layout.py) writes them to [`Agentic_Agent_Layout.thy`](../calls/Agentic_Agent_Layout.thy) for the Raspberry Pi 4. Isabelle proves there that they pass, and CI repeats that. A test fails if the file is out of date.

What is assumed about the start is `as_described`, together with the kernel’s invariants and two of the [plain conditions](#plain-conditions), `no_grant` and `channels_apart`. [The next section](#from-boot) is about the last three:

| Part | Meaning | Support |
| --- | --- | --- |
| `slots_as_described` | Each slot of the monitor’s CNode and of the domains’ CNodes holds what the description says, and is empty otherwise. This covers which object a capability leads to and its rights, but not badges | `make sandbox-capabilities` compares it with the kernel’s list, from a debug kernel. The list shows the rights of the domains’ capabilities, and only the kind of the monitor’s |
| `parties_as_described` | Each domain is an untrusted party with one thread, and with the CNodes that the description gives it. The monitor, its CNode and the endpoints belong to none of them | The first part is what the description asks for. The rest is how we name the parties |
| `derived_from_loader` | Every capability that was derived from another was derived from one in the loader’s own CNode | We read the loader’s source at the pinned commit: it copies each of these capabilities from its own. No test covers this |

The state is the one in which the loader has just suspended itself. No domain has run by then, because they all have a lower priority. The monitor has the same priority as the loader, so it may already have made some of `start.c`’s calls. Those change nothing that `as_described` speaks of.

From there on the theorem about runs covers `start.c`, because the calls that it makes are on the list:

* To count the full slots, it copies from slot 0 to each of them. Slot 0 is always empty, so no copy succeeds. The plan calls such a slot `Unused`, and `planned_run_keeps_plan` proves that it stays empty.
* It reads the program counter of each domain’s thread, without suspending it.
* It maps the servers’ buffers, with a function that `proofs/calls/` covers.

That `start.c` makes no other calls is [proved from its C code](../calls/README.md#what-the-start-does).

### From boot

`agent_image_from_boot` is about the image that runs an agent, from the moment the kernel starts its first thread:

1. **The kernel starts its first thread.** The kernel’s invariants are assumed for this moment (`sound`). l4v assumes the same: its model starts there, and no proof covers the kernel’s own start-up code. One part, `valid_cur_hyp`, is about virtual processors and is not in l4v’s list of starting conditions.
2. **Start-up runs.** `kernel_invariants_from_boot` allows any steps here, by any threads. So the loader, which has far more rights than the monitor, may do anything and the invariants still hold.
3. **The state is as the description says** (`agent_started`). This is assumed, since no proof covers the loader. It is the same moment as [above](#the-monitors-slots-at-the-start).
4. **The domains and the monitor take turns**, for any number of steps. The three rules hold throughout, and the monitor’s slots fit the plan.

`agent_started` consists of `as_described`, from the section above, and these:

| Part | Meaning | Support |
| --- | --- | --- |
| `rest_as_described` | The untrusted parties are the domains. A domain’s thread has one of the domain’s CNodes and its own page tables. No slot outside the listed CNodes holds an endpoint capability with the grant right, and none lets its holder answer a call or change scheduling domains. No thread waits with the grant right. Endpoints and notifications belong to nobody with a thread. The page tables of a domain lead only to its own (`own_tables`), and it handles only its own interrupts | `make sandbox-capabilities` lists the page tables and most slots. It looks for endpoint capabilities with every right in the slots that start-up leaves behind |
| `own_mappings` | The monitor’s page tables lead only to its own, and its thread has no virtual processor | The same list, for the tables. The description creates no virtual processor |
| `policy_fits` | Choices about the policy, such as that each interrupt belongs to the party of its slot | How we name the parties |

The description itself has to keep the domains apart. `layout_apart` checks that a domain holds only endpoints without the grant right, notifications, its own CNodes and devices, and that the monitor’s endpoints lack the grant right too. Isabelle proves this for the agent’s image (`agent_layout_apart`), next to `agent_layout_fits`.

**Virtual processors.** `no_vcpu_active` was an assumption at every entry of the monitor. `own_mappings` now says that the monitor’s thread has no virtual processor. This stays so over a run, because the domains cannot change the monitor’s thread and none of the monitor’s calls gives it one. The kernel keeps the active virtual processor in step with the running thread, so none is active when the monitor enters the kernel. `request_run_is_planned` turns every run of `request_step`, which does not have the assumption, into one that the other theorems speak of.

### The message of each call

`sends` in [`Agentic_Kernel_Calls.thy`](../calls/Agentic_Kernel_Calls.thy) says what each call puts into the message. The numbers for mapping and unmapping depend on the kernel’s configuration. The argument that this is what the kernel reads has two parts:

1. **What the library leaves.** [`proofs/calls/`](../calls/README.md#sel4s-library) proves, from the C code of libsel4 at the pinned commit, that each function enters the kernel once, with registers and memory that hold the call (`passes_on`). This is for all arguments, and for all 14 functions that the monitor uses.
2. **What the kernel finds.** `passed_on_call_carries` proves `carries` from that, if the entry is `delivered`. `library_run_keeps_plan` is the result for whole runs.

`delivered` is assumed. It says that nothing is lost on the way into the kernel:

| Part | Why it is assumed |
| --- | --- |
| The registers that the kernel saved for the thread are the ones that the program had | It is about the processor and the first instructions of the kernel, which are assembly |
| The number in register x7 selects the kernel’s system call. `syscall_number` lists the numbers | The kernel’s C code does this before l4v’s model starts. We compared the numbers with `syscall.h` by hand |
| The message buffer that the kernel finds for the thread is the memory that the program sees at `ubuf`, the library’s address for it | It depends on the monitor’s page tables, and on the loader giving the same page to the kernel and to the program |

## Plain conditions

`set_apart` asks for five things. The first two are about the whole system, and the others about one untrusted party. The last column says what supports each of them for the sandbox, besides [the theorem](#from-boot) that they follow if the state is as the image’s description says.

| Condition | Meaning | Support |
| --- | --- | --- |
| `no_grant` | No endpoint or reply capability has the grant right, and neither has any message that waits. The one exception is the master of a thread’s own reply capabilities | `make sandbox-capabilities` checks the endpoints of the domains, and looks for endpoint capabilities with every right elsewhere. Replies and waiting messages get the right only from an endpoint capability |
| `channels_apart` | An endpoint or notification never belongs to a party that has a thread | How we name the parties |
| `own_caps` | The party’s capabilities are to endpoints, notifications, replies, mapped pages, and its own objects, interrupts and address space | `make sandbox-capabilities` lists its CNode and page tables. The list leaves out some slots of its thread, such as the one for its message buffer |
| `own_derived` | Nobody else holds a capability derived from one of its own, except a reply | Not in the kernel’s list. The domains cannot copy capabilities, so nothing should be |
| `own_tables` | Its page tables lead only to its own page tables, and its address-space numbers to its own address spaces. It has no virtual processor | `make sandbox-capabilities` for the tables. The rest is not in the list, and the system’s description creates no virtual processor |

## An example with an agent

`agent_at_work` is one kernel state, written out object by object, in which an agent runs and the monitor waits for its request. It shows that no condition rules out an agent, so the theorems say something about systems that have one. It adds these to the kernel’s initial state in l4v:

* An agent that is running. It holds a badged capability to call the monitor (`agent_can_call`), and nothing else in its CNode. Its address space has two page tables and one page that it can read and write.
* A monitor that waits on the endpoint, with a message buffer. Its CNode follows the start-up plan in small, with a slot of each kind: the right to receive on the endpoint, its own thread and CNode, the agent’s thread, CNode and address space, an endpoint and a notification of a tool, a page, a spare slot, and one that is always empty. The monitor’s endpoint has a party of its own (`Requests`), and those of the tool share one (`Channel`).
* A CNode that nobody can use, with the capabilities that start-up leaves behind.

The state is smaller than the sandbox. It has one agent and no devices. The tool has an endpoint, a notification and a page, but no thread. The monitor has no address space of its own, and no capability is derived from another. We chose it by hand, and nothing connects it to the state that start-up really leaves. It meets the [conditions on that state](#from-boot), for a description of its own (`from_boot_witness`).

## An example in which the monitor makes a call

In `agent_at_work` the monitor waits. `monitor_at_work c` is a second state, in which it runs and is about to make the call `c`. It differs from the first in what a request changes:

* The monitor runs, and its endpoint has no queue. The agent is ready to run and waits for its turn.
* The monitor’s message buffer holds the arguments and capability addresses of `c` that do not fit into registers.
* When the monitor’s program enters the kernel, its registers hold the rest of the message (`call_context c`).

`monitor_call_witness` proves this for every call `c` that is on the list for the example’s slots. `example_calls` shows that the list has calls of all 14 kinds, such as the mint and the copy that grant a tool. The theorem says that together these hold:

* The run may start or go on from there (`may_go_on`), the slots fit the plan (`on_plan`), and the monitor’s page tables lead only to its own (`own_mappings`). These are the starting conditions of `library_run_keeps_plan`. Those of the theorems about memory and capabilities also name a place or a slot, and `monitor_bounds_witness` has examples of these.
* The entry passes on the call as libsel4 does (`passes_on`), and the kernel starts from it (`delivered`). So `carries` holds. `no_vcpu_active`, `follows_plan` and `alone` hold too, and `may_do` allows the call.

So no condition of these theorems rules out a monitor that uses its capabilities.

`suspend_step` follows one call to its end. From that state, there is a step of `library_run_keeps_plan` in which the monitor suspends the agent with the capability in slot 3. The agent is running before the step and stopped after it, and the monitor goes on. This shows that such steps exist, so the theorems about runs do speak of them. That every result of the call is like this is proved [separately](#suspending-and-resuming-a-domain).

The agent does not wait for an answer in this state, as it would after a real request. No proof shows that a run leads from `agent_at_work` to `monitor_at_work`.

## What is not proved

* **That the loader does what the description says** (`agent_started`). If it does, the rules hold from then on, which is [proved](#from-boot) for the image that runs an agent. seL4’s loader is a C program without a proof. The kernel’s list, which `make sandbox-capabilities` tests on x86-64 and on AArch64, supports this, but it comes from debug kernels.
* **That the kernel’s start-up code leaves its invariants true.** l4v assumes this too.
* **Anything about x86-64.** l4v proves integrity for 32-bit Arm, AArch64 and RISC-V, and not for x86-64, where it has the invariants and the correctness of the C code only. So none of these theorems holds for the sandbox’s x86-64 images, and more work here cannot change that. It would take a new proof of integrity in l4v.
* **That the kernel starts from the registers and the memory that seL4’s library leaves** (`delivered`). [The table above](#the-message-of-each-call) has its parts. That the library puts the arguments there is proved, for AArch64.
* **The two proofs meet only in the list.** They share the definition `listed`, but run in separate Isabelle sessions, because they need different versions of some libraries. No single theorem says that the C code keeps the rules.
* **What the monitor’s other calls achieve.** [Suspending and resuming](#suspending-and-resuming-a-domain) have the effect that `THM-17` assumes, and so have the calls that [give and take back grants of tools](#giving-and-taking-back-a-grant) and those for [memory](#mapping-unmapping-and-wiping-memory). [`THM-18`](../../docs/spec/proofs.md#the-c-monitor-and-the-kernel-together-thm-18) joins them with the C proofs, through conditions that both sides share, in [`proofs/joined/`](../joined/README.md). What `plat_do_ask_server` assumes about the tool servers is not proved.
* **That the TLB and the caches work.** The abstract specification has neither, so this is [assumed](#mapping-unmapping-and-wiping-memory).
* **Everything that the monitor changes.** The [bounds](#what-the-monitors-calls-change) are about memory and the slots of CNodes. They do not say what happens to the registers of threads, to the slots inside threads, or to buffers that the monitor hands out. That the monitor’s page tables lead only to its own (`own_mappings`) is assumed for the start.
* **That secrets stay secret.** Integrity is about changes, not about reading. What a program reads is limited by [its page tables](#what-a-domain-can-do-between-requests), and [what the kernel’s answers can be](#what-a-program-learns-from-sel4) is proved too. This is not a theorem about secrets, which compares two runs. [`proofs/joined/`](../joined/README.md#two-whole-runs-with-different-secrets) has that.
* **Anything below seL4’s abstract specification.** seL4’s refinement proofs connect that to the C code, and this session does not build them.

The kernel configuration is the one of `SEL4_KERNEL=verified` for the Raspberry Pi 4 (`AARCH64_bcm2711_verified.cmake`).

[The specification](../../docs/spec/proofs.md#sel4s-integrity-proofs) has the conditions for the import, and what has been reviewed.
