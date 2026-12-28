# seL4’s integrity theorem

`Agentic_Integrity.thy` applies seL4’s own [integrity theorem](../../docs/literature/papers/sewell2011-sel4-integrity.md) to the policy that [`Agentic_Integrity_Policy.thy`](../theories/Agentic_Integrity_Policy.thy) builds for the sandbox. It imports the theorem from seL4’s proofs, [l4v](https://github.com/seL4/l4v), so it is a session of its own. `Agentic_seL4` still imports nothing but HOL, and no registered theorem depends on this one.

```bash
make check-integrity    # needs Docker, 16 GB of memory, and 2 GB of disk besides the images
```

The first run also checks the parts of l4v that the theorem rests on. That takes 35 minutes to an hour on four to eight cores. Later runs take about a minute, because the results are kept in `workspace/.isabelle-integrity`. CI does not run it.

| File | Purpose |
| --- | --- |
| `Agentic_Integrity.thy` | The theorems below, and an example state |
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
| `agent_at_work_invs` | The kernel’s own invariants hold in an [example state with an agent](#an-example-with-an-agent) |
| `agent_at_work_set_apart` | So do the plain conditions, for the agent |
| `monitor_entry_witness` | The same state meets the conditions on the monitor’s entries for an interrupt, a yield and a reply. It is [not an example of the monitor using a capability](#what-is-not-proved) |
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

`may_do` lists what the monitor may enter the kernel for. This is every kind of call in [`platform_sel4.c`](../../sandbox/monitor/src/platform_sel4.c) and [`serve.c`](../../sandbox/monitor/src/serve.c):

| Call | Condition |
| --- | --- |
| Copy or mint a capability | It is to an endpoint or notification that is a channel, without the grant right, and comes from a slot that no untrusted party owns |
| Delete or revoke a capability | It is to an endpoint or notification, or the slot is empty |
| Suspend or resume a thread | The thread belongs to an untrusted party |
| Map or unmap a page | The capability to the page is in a slot that no untrusted party owns |
| Set a priority, signal, or yield | None |
| Wait for a request | On a channel, with a capability that has no grant right |
| Reply | The reply capability has no grant right |
| Interrupt, at any time | None. It may also cut a revocation short |

A channel is a trusted party that does not hold the grant right to itself, such as an endpoint. Three more conditions apply to every entry. The rules and the kernel’s invariants hold before it (`may_run`), the addresses that the monitor uses lead to capabilities (`finds_capabilities`), and no virtual processor is active (`no_vcpu_active`). The theorem is about the monitor as the kernel sees it. [`proofs/calls/`](../calls/README.md) proves that the C code makes only the calls on a list that matches this one. **No proof connects the two lists**, or shows that `finds_capabilities` holds.

## Plain conditions

`set_apart` asks for five things. The first two are about the whole system, and the others about one untrusted party. The last column says what supports each of them for the sandbox. None of it is a proof.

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
* A monitor that waits on the endpoint. It holds the right to receive there, and a capability to the agent’s thread.
* A CNode that nobody can use, with the capabilities that start-up leaves behind.

The state is smaller than the sandbox. It has one agent and no tool servers, notifications or devices. The monitor has no address space of its own, and no capability is derived from another. We chose it by hand, and nothing connects it to the state that start-up really leaves.

## What is not proved

* **That the sandbox keeps the rules when it starts.** That would need `set_apart` and the kernel’s invariants for the state that start-up leaves. The kernel’s list, which `make sandbox-capabilities` tests on x86-64 and on AArch64, comes from debug kernels, and no proof connects it to that state.
* **That each call of the monitor’s C code is one that `may_do` allows.** The theorem takes this as a condition. Which calls the C code makes, and with which arguments, is [proved](../calls/README.md#what-is-proved). That the kernel turns them into what `may_do` allows is [not](../calls/README.md#what-is-not-proved): nothing connects those arguments, or the slots that they name, to l4v’s model of the kernel.
* **An example in which the monitor runs and uses a capability.** In the example state the agent runs and the monitor waits. So no theorem shows that the conditions on copying, deleting, suspending and mapping can hold in a state with the kernel’s invariants.
* **What the monitor changes.** The theorems about the monitor say that the rules still hold. They do not bound which memory and capabilities its calls change, so `run_memory_unchanged` and `run_capabilities_unchanged` still stop at the monitor’s next turn.
* **That secrets stay secret.** Integrity is about changes, not about reading.
* **Anything below seL4’s abstract specification.** seL4’s refinement proofs connect that to the C code, and this session does not build them.

The kernel configuration is the one of `SEL4_KERNEL=verified` for the Raspberry Pi 4 (`AARCH64_bcm2711_verified.cmake`).

[The specification](../../docs/spec/proofs.md#sel4s-integrity-proofs) has the conditions for the import, and what has been reviewed.
