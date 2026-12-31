# Sandbox specification

The design of the secure sandbox as it currently stands. The reference model in [`sandbox/model`](../../sandbox/model) implements this specification, and the seL4 implementation will follow it. Challenge and objective identifiers refer to [objectives.md](../project/objectives.md). See [README.md](README.md) for how specifications are changed, and [related work](../related-work.md) for the research behind the design.

## Platform (C1)

[Microkit](https://github.com/seL4/microkit) and [CAmkES](https://docs.sel4.systems/projects/camkes/) fix the capability distribution at build time and do not let one protection domain create, narrow or revoke capabilities in another while the system runs. Microkit 2.4.0 can give a domain capabilities to another domain’s thread, scheduling context and address space, but none to a CNode, endpoint or frame. Its [roadmap](https://github.com/seL4/docs/blob/master/projects/microkit/roadmap.md) plans domains that are loaded at run time, from resources that are still fixed at build time. The sandbox therefore uses a **dedicated capability monitor built on the seL4 API**: a component started with authority over the agent and tool domains (from a [capDL](https://docs.sel4.systems/projects/capdl/) specification) that carries out the operations below with `seL4_CNode_*` and page mapping calls (see the [seL4 Reference Manual](https://sel4.systems/Info/Docs/seL4-manual-latest.pdf)).

This needs no changes to existing tools, maps one to one onto the reference model, and gives the monitor full control of the derivation tree, including the per-grant intermediate copies that revocation of endpoint capabilities relies on. The cost is more custom code in the trusted base (metric P3) and a design that is less familiar to teams using Microkit, which matters for reuse (S5).

The control interface in [`monitor.h`](../../sandbox/monitor/include/agentic/monitor.h) is kept independent of the platform, so that the operations, tests and scenarios carry over if the platform changes. An **extended Microkit**, in which a designated protection domain receives CNode capabilities to others and the system description declares which objects it may hand out, is the expected route to adoption once the operations are stable. The platform choice should be looked at again if a Microkit release offers frame and endpoint capabilities to a domain. CAmkES with a privileged component is not pursued: it is heavier, and new seL4 systems increasingly use Microkit.

### Structure of the monitor

The monitor has two halves. The **core** decides every request and keeps the state listed [below](#state-the-monitor-keeps). It makes no kernel calls. The **platform layer** carries out what the core decides, through the functions in [`platform.h`](../../sandbox/monitor/include/agentic/platform.h). It is [proved](../../proofs/calls/README.md) to make only the kinds of kernel call that it needs. The core can therefore be tested on a host against the reference model, and the refinement proof can treat the platform layer as an assumption.

Each platform function either succeeds or leaves the capability as it was, or with less access if only the first of several kernel calls worked. If one fails while a capability is being issued, the monitor removes what it had done and returns `AGENTIC_KERNEL_ERROR`. If it cannot remove it, it suspends the holder for good, because the core has no record of that capability and could never revoke it. If one fails during a clean-up, the monitor still attempts the remaining steps and returns `AGENTIC_CLEANUP_FAILED`. The holder then stays suspended for good.

### When a domain is suspended

The monitor suspends a domain **only while it waits for a tool server** about that domain’s capability. That is the case when a `revoke`, `narrow` or cut-off takes `write` or `call` on an endpoint away. A domain that loses a buffer [loses its endpoints on the buffer’s server](#a-lost-buffer-ends-access-to-its-server), so a `grant` that takes a buffer from its last client can suspend that client. Any other `mint`, `grant` or `declassify`, or change to a buffer, leaves the domain alone, unless it raises a taint that cuts off a tool.

The reason is that suspension has a side effect. `seL4_TCB_Suspend` cancels a call that the domain has in flight to any tool, and the domain makes the call again when it resumes. Suspending less often repeats fewer calls. The [tool protocol](#calls-that-are-repeated) handles the ones that remain.

Leaving the domain alone is safe because of priorities. The monitor has the highest priority on a single core, so no other domain runs between its kernel calls. A domain cannot read a newly granted buffer before its taint is raised, because it does not run at all until the monitor has finished or has suspended it. In the [experiment](../../experiments/kernel-questions/README.md) (`W1`, `W2`), another domain got in between the calls at equal priority and never at the top priority. The rule depends on three conditions:

* The system has one core.
* The monitor’s priority is above every other domain’s, and no domain holds a capability to a thread, so none can change a priority.
* The monitor does not block in the middle of a request, except in the wait for a tool server.

If a change fails, the domain is suspended for good, whether or not it was suspended before.

### Waiting for a tool server

A server that never answers must not stop the monitor, and a kernel without MCS has no time limit on a call. The monitor therefore never calls a server. It shares one page with each, a **mailbox**, and works as follows:

1. The monitor writes the badge, what to do about it (`drain`, `abort` or both) and a message number in the mailbox. It signals a notification that is bound to the server’s thread. The kernel delivers this before any request that is queued on the server’s endpoint.
2. The monitor lowers its own priority to that of the tool servers and gives up the processor with `seL4_Yield`, at most 100 times. Agents have a lower priority than tool servers, so they still do not run.
3. The server does what the mailbox says, writes the result, and copies the message number to show that it has finished.

If the number does not appear in time, the clean-up fails and the holder stays suspended. A late answer carries an old number, so it is never taken for the answer to a later message, and the monitor can ask the same server again. An unanswered message is replaced by the next one. The monitor keeps its own copy of the number, because the server can write to the whole page. A dishonest server can say that it has cleaned up when it has not, as it could in a reply. That does not break [confidentiality](proofs.md#servers-that-remember-and-sanitisers-that-count).

This limits the processor time a server gets, which is about one second with the default time slice, and not elapsed time. A server that never stops costs that much at every later revocation. A server that blocks on a device gives up the processor, so the monitor would stop waiting almost immediately. That fails safely, but every clean-up would fail. **A tool server must therefore wait for nothing except its own endpoint and the notification bound to it.** A tool that needs a device holds the client’s call and goes on receiving, and [another domain waits for the device](#networked-tools). The server is then always ready for the monitor, however long the device takes, and the monitor needs no timer. The limit also relies on the kernel’s timer interrupt to take the processor from a server that never stops.

### Starting the system

seL4’s capDL loader is the root task. It creates the system from a [capDL specification](#starting-from-a-capdl-specification), which is a file that can be reviewed: every domain, page and capability is in it. The agent gets no capability to its own CNode, address space or thread. Until 27 December 2026 a custom root task, which then became the monitor, started the sandbox image and the agent image.

The monitor is a program like the others. It starts with only what it uses, which is 163 capabilities in the sandbox image:

* its own thread and CNode, and the control endpoint, on which it can only receive;
* each domain’s thread and address space, and the CNodes of the domains that can be given endpoints;
* each tool’s endpoint, without the rights to receive or to pass on capabilities, and the notification that wakes its server;
* one capability for each page and each domain that can be granted it.

Everything else stays with the loader: free memory, the control of interrupts and address spaces, devices, and the domains’ own pages. Most of those capabilities cannot be deleted, because that would unmap the pages. The [two kinds that matter](#conditions-of-sel4s-integrity-theorem) are. The loader then suspends itself for good, and no other thread can reach its CNode. The monitor counts its capabilities and stops if the number is not the expected one. It also stops if any domain has run before it is ready, because [the proofs](../../proofs/refinement/README.md#setting-up-the-monitor) start from a system in which no message has been sent.

This limits what a flaw in the monitor could do. It could still misuse every domain that it controls, and it still has its own view of each buffer, store and mailbox. It could not create objects, take over a device or interrupt, or reach a domain’s private memory through a capability to it. Control of a domain’s thread and address space is still enough to run code in that domain, so the monitor stays fully trusted.

**The capability distribution is recorded** for the [sandbox image](../../evaluation/results/capabilities/sandbox.txt) and the [agent image](../../evaluation/results/capabilities/agent.txt), on x86-64 and on [AArch64](../../evaluation/results/capabilities), from the kernel’s own list. `make sandbox-capabilities` builds both, compares them with the record, and checks [rules](../../evaluation/README.md#who-holds-what) that every image has to keep. So the kernel confirms what the specification says, and the loader and the tools that write the specification need less trust.

#### Conditions of seL4’s integrity theorem

seL4’s [integrity theorem](../literature/papers/sewell2011-sel4-integrity.md) could bound what an untrusted domain changes between two requests to the monitor. It asks for a policy that covers every capability in the system, even one that no thread can reach. Two of its conditions are about what start-up and the monitor hold, and the system keeps them:

* **No capability to an endpoint has the grant right** (`policy_wellformed` in l4v’s `Access.thy`). With it, everyone who receives on the endpoint would count as able to control the monitor.
* **No capability controls the scheduler’s domains** (`domain_sep_inv`). The kernel gives one to the first thread, and start-up deletes it.

`make sandbox-capabilities` checks what is left behind on both platforms. It finds an endpoint capability that has every right, and not one that has the grant right alone. **The policy.** The theorem is used for one untrusted domain at a time, while that domain runs. Its policy has to contain all the authority that anyone holds, and be well-formed for that domain. [`Agentic_Integrity_Policy.thy`](../../proofs/theories/Agentic_Integrity_Policy.thy) defines the smallest such policy and proves that it is well-formed if three rules hold:

1. Nobody has the grant right on anything but itself. On a kernel without MCS every thread has it on itself, through the capability that its reply capabilities come from.
2. The untrusted domain controls nothing but itself: its own thread, CSpace, address space and devices.
3. Nobody uses another domain itself as an endpoint. This always holds, because endpoints are separate objects.

The rules do not depend on which tools, buffers and stores the monitor has granted, since it grants none of these. So a policy exists after every request, and it can be chosen again each time. `make sandbox-capabilities` works out the authority from the kernel’s list ([`integrity.py`](../../evaluation/integrity.py)) and tests the rules for every domain but the supervisor.

**What the policy lets an untrusted domain change**, besides itself: the pages that it can write, the endpoints and notifications that it can use, and the threads that wait there. It also counts the notifications of the network and the clock, because an interrupt can arrive while any domain runs. The theorem would rule out every other change to memory or to the kernel’s objects.

**The theorem is applied in Isabelle** to any kernel state that keeps the rules, in [`proofs/integrity/`](../../proofs/integrity/README.md), which imports l4v. While an untrusted domain runs, one entry into the kernel leaves every other party’s memory and capabilities as they were, with the exceptions listed there. The rules themselves follow from [plain conditions](../../proofs/integrity/README.md#plain-conditions) on capabilities, threads, page tables and derivations. Untrusted domains cannot break them, whatever they ask of the kernel and whatever their programs do in between, so they last until the monitor’s next turn. Over that [whole run](../../proofs/integrity/README.md#a-whole-run), memory that none of these domains can write to and that is no message buffer stays the same, and so do the other parties’ capabilities, except for replies to these domains. An [example state](../../proofs/integrity/README.md#an-example-with-an-agent) with a running agent and a waiting monitor meets every condition on them at once, so these conditions do not rule out a system like ours.

**The monitor’s own kernel calls keep the rules too**, if it asks only for what [`may_do`](../../proofs/integrity/README.md#the-monitors-own-calls) lists. That covers every kind of call in `platform_sel4.c` and `serve.c`: copying, minting, revoking and deleting endpoint capabilities, stopping and resuming domains, mapping and unmapping pages, signals, replies, and waiting for a request. So the rules last over a run in which the domains and the monitor take turns. [`proofs/calls/`](../../proofs/calls/README.md) proves from the C code that it makes only the calls on a list, whatever it is asked and whichever calls fail. seL4 takes each call on that list as one that `may_do` allows, which is [proved](../../proofs/integrity/README.md#from-the-c-codes-calls-to-the-kernels-requests) for a monitor whose slots hold what start-up planned. They do so over the [whole run](../../proofs/integrity/README.md#the-monitors-slots-over-a-whole-run) if they did at the start. For the image that runs an agent, they do at the start if the loader [does what the description says](../../proofs/integrity/README.md#the-monitors-slots-at-the-start).

**What the monitor does for one domain leaves the others alone.** Over a run in which chosen domains and the monitor take turns, [memory stays the same](../../proofs/integrity/README.md#what-the-monitors-calls-change) if neither they nor the monitor own it or have the right to write to it, and it is no message buffer. Capabilities in the CNodes of everyone else, and in the monitor’s own, stay the same too, apart from the slots that the monitor refills and three exceptions listed there. This assumes that the monitor’s page tables lead only to its own at the start.

**A domain that the monitor suspends is stopped, and stays so until the monitor resumes it.** This is [proved](../../proofs/integrity/README.md#suspending-and-resuming-a-domain) of seL4’s abstract specification, whatever the domain was doing and whatever other domains do. seL4 never refuses the call. `THM-17` assumes both. The other platform calls that it relies on do not have such a proof yet.

**What is not shown.** That the loader leaves the state that the description asks for, and that this state keeps the rules, is tested or argued, and not proved:

* What the plain conditions ask of the kernel’s state is checked on the kernel’s list by a script and not by a proof, and the list is from a debug kernel, which no proof covers. On AArch64 its listing code is [corrected](../../sandbox/system/kernel-list.patch) too. The description of the system is the same as for the verified configuration, apart from the console.
* The list is taken at the end of start-up. That seL4’s own library passes on the arguments of each call unchanged is an argument. That start-up tells the monitor the right slots is proved for the description of the agent image, and a [test](../../proofs/calls/README.md#what-is-tested-and-not-proved) for the others.
* The list does not show which capability was derived from which. A domain counts as controlling the holder of whatever is derived from its capabilities. Domains cannot copy theirs, so nothing should be. The loader makes every capability from one of its own, which we checked by reading its source.
* The theorem’s other assumptions, such as the kernel’s own invariants after start-up, are not checked.

#### Starting from a capDL specification

Every image starts this way: the sandbox image, the agent image, the scenario image and the benchmark images.

* [`sandbox.py`](../../sandbox/system/capdl/sandbox.py), [`agent.py`](../../sandbox/system/capdl/agent.py), [`scenario.py`](../../sandbox/system/capdl/scenario.py) and [`benchmark.py`](../../sandbox/system/capdl/benchmark.py) each describe a system: domains, objects, capabilities and pages, and for the agent image also the devices with their interrupts. They take their numbers from the C headers, and the compiler checks that they read them correctly.
* [`write_spec.py`](../../sandbox/system/capdl/write_spec.py) turns that into the specification for the loader and into tables that tell the monitor which capability is in which slot.
* [`start.c`](../../sandbox/system/src/start.c) is the start of the monitor, which is then a program like the others. It never holds free memory or any other capability that it does not use. It counts what it holds and stops if the number is not the one in the description, or if any domain has run. The core sets up its tables in one call (`agentic_set_up`), which is [proved](../../proofs/refinement/README.md#setting-up-from-a-table) to leave the state that the proofs about the operations start from.
* [`capdl_finish.c`](../../sandbox/system/src/capdl_finish.c) runs at the end of the loader and deletes what the integrity theorem does not allow. The build adds the call to seL4’s source, and stops if that has changed.

The harness writes the tasks for the agents into the finished image. The loader copies the parts to where they belong: each task’s [own stores](#a-new-domain-for-each-task) and brief, the lists of allowed sites and recipients, and the time limit. The monitor can read only the page with the flags, one of which starts the system without labels, to measure what the policy changes.

One scenario image serves every [scenario](../../evaluation/README.md#results-on-sel4). Its domains and capabilities are fixed, and a scenario leaves some of them unused. The harness writes the rest into a copy of the image: the labels, which domain serves each buffer, and the contents of the stores. In this image the monitor therefore reads its tables of objects from the setup, and not from its own program. In the other images the harness cannot change them.

Two checks compare the descriptions of the sandbox image and the agent image with the record of who holds what. A host test does so without booting anything, and `make sandbox-capabilities` asks the kernel after the loader has finished.

### Kernel configuration

| Use | Kernel | Reason |
| --- | --- | --- |
| First implementation | x86-64 debug kernel in QEMU, without MCS. The same system also runs on AArch64 in QEMU, with a [debug kernel](../running-sel4.md#on-aarch64) or the [verified configuration](../running-sel4.md#on-the-verified-configuration) | It already builds and boots |
| Reference design | AArch64 on a Raspberry Pi 4, without MCS, starting from `AARCH64_bcm2711_verified.cmake` | seL4’s integrity and confidentiality proofs cover this kernel ([but not yet this system](#what-sel4s-proofs-give-the-sandbox)), and the board can also run the baselines for P2 |

seL4 has no integrity or confidentiality proof for x86-64, and none was found for MCS kernels. Results from the first implementation therefore cannot rest on those theorems. The evidence for these choices is in the [kernel design proposals](../proposals/kernel-design.md) and the [hardware proposal](../proposals/performance-hardware.md). If the sandbox cannot run on the Raspberry Pi 4, the fallback is ZynqMP (`AARCH64_zynqmp_verified.cmake`), which differs only in the board.

The verified configuration limits what a system may rely on. Each of these holds for the reference design, and the current code follows them:

* **The kernel prints nothing**, and has no debug system calls. A program prints only if the loader gives it a port. A thread that faults without a fault handler stops without a message.
* **The kernel lists only 50 regions of memory** for the root task, and the rest is lost. On the Raspberry Pi 4 40 of them are devices when it has 1 GB. How much memory the rest hold depends on where the root task’s image ends, and it can be under 4 MB on any size of board. [`pad_bcm2711.ld`](../../sandbox/system/pad_bcm2711.ld) places the end so that at least 124 MB is left. More would need a different kernel configuration, which the proofs do not cover.
* **The root task has 2<sup>12</sup> capability slots.** The capDL loader uses two for each page, so the programs have to be small: their heap is 64 KB, and their debugging information is left out.

Performance figures need the kernel option `KernelArmExportPMUUser`, which gives user programs the cycle counter. The verified configuration leaves it off, because it opens a timing channel. It is for measurement only and must be off in a deployment.

### What seL4’s proofs give the sandbox

A proof about the kernel helps only if the system on top meets its conditions. For the reference design ([evidence](../literature/reports/2026-12-27-p3-automated-review.md)):

* **Functional correctness applies.** Every kernel call does what seL4’s specification says, whatever capabilities exist.
* **The integrity theorem covers untrusted domains between monitor requests**, in any state that meets its [conditions](#conditions-of-sel4s-integrity-theorem). That is proved in Isabelle, and so is that the monitor’s kernel calls leave such a state if they meet conditions of their own. That start-up leaves such a state, and that the monitor’s code meets those conditions, is tested or argued, and not proved.
* **The confidentiality theorem does not apply.** It needs one fixed policy in which no domain controls another. Confidentiality rests on this project’s [own theorems](proofs.md).

### Moving to an MCS kernel

The design does not use MCS until seL4 has integrity and confidentiality proofs for it. On MCS a server holds each call in a **reply object**, and a thread needs a scheduling context to run. A port has to follow these rules. The names in brackets are lines of the [experiment](../../experiments/kernel-questions/README.md).

* **Each tool server and the monitor have their own scheduling context.** A server without one runs on its caller’s. If the monitor suspends such a caller, the context stays with the server, and the caller does not run when it is resumed (`R1`, `R2`). With its own context, a server behaves as it does without MCS: the late reply goes nowhere and the caller makes the call again (`M7`, `M8`).
* **One reply object for each call that a server holds.** Receiving with an object that already holds a call cancels that call, and its caller stops with no error (`S4`).
* **A call can be aborted without the server’s help.** If the monitor destroys the reply object, by removing every capability to it, the server can no longer answer. The caller stops until it is suspended and resumed, and then makes the call again (`R3`, `R4`), which fails if its capability is gone. The monitor has to keep the original capability, so that it can revoke the server’s copy, and create a new object for the server afterwards. This removes trust in the server for replies. The server can still act on what it has read.
* **A domain can be stopped without repeating its calls**, by taking its scheduling context away instead of suspending it (`S1` to `S3`).

## Components

```mermaid
flowchart LR
    Sup[Supervisor<br/>policy engine] -->|control endpoint| Mon[Capability monitor]
    Mon -. CNode caps .-> Agent
    Agent[Agent PD<br/>agent loop and LLM context] -->|badged endpoint| FS[File store]
    Agent -->|badged endpoint| Exec[Code execution]
    Agent -->|shared buffer| FS
    Agent -->|badged endpoint| San[Sanitiser]
    San --> Net[Network PD]
    Agent -->|badged endpoint, revoked on taint| Net
    Net --> Ext((External<br/>services))
    Agent -->|badged endpoint| Inf[Inference]
```

| Component | Role | Trusted for |
| --- | --- | --- |
| seL4 kernel | Enforces capabilities, isolates address spaces | Everything (verified) |
| Capability monitor | Holds the original capability to every agent-facing object, every capability to a buffer’s frame, and a CNode capability to each agent’s CSpace. Carries out the six operations and the clean-up protocol. | Containment and confidentiality |
| Supervisor | Decides which operations to request, from the task and [the policy](#the-supervisors-policy). May be fooled by the agent. | Availability only: the monitor’s invariants hold whatever it requests |
| Agent PD | Runs the agent loop and holds its context. Assumed fully compromised. | Nothing |
| Tool servers | One protection domain per tool. Serve clients identified by badge. Label the data they return. | Correct labelling of replies; cleaning up when told |
| Sanitiser | The only route from a tainted domain to an external service. Applies declassification rules. | Confidentiality (application layer, C4) |
| Network PD | Owns the network device. Every external service is reached through it. | Forwarding only what it is sent |

The threat model treats the agent as adversarial: a prompt injection is assumed to succeed, so the question is always what the compromised agent can then do. The supervisor is in the loop but outside the trusted base for safety properties, which is why the monitor refuses some requests the supervisor makes (scenario PE-003).

### Inference is a sink

If the language model runs on a remote service, every prompt sent to it carries the agent’s context out of the system. The inference channel is therefore an external sink with its own clearance, like email or web fetch. A policy that lets a tainted agent keep calling a remote model has declassified everything in its context to the model provider. Local inference avoids this but costs hardware.

The rules are:

* **A tainted agent may not use a remote model by default.** An external service has an empty clearance, so the taint cuts it off.
* **A deployment may name the labels that a provider can receive**, as the clearance of that provider’s endpoint. This is a decision to release every prompt with those labels to the provider. It is made when the system is configured, for each label, and no request at run time can change it. An agent with any other label is still refused.
* **The endpoint’s label includes its clearance**, to meet the [`tight` condition](proofs.md#configuration-condition). An agent that uses it is therefore tainted with those labels. An agent that should stay untainted uses a separate endpoint with an empty clearance.
* **“Remote” means outside the system that the monitor controls.** A model server on the same computer, outside seL4, is remote.
* **A local model is an ordinary tool inside the system.** A server that keeps text from one client’s prompt must not let it reach another, so clients with different labels need separate servers, or a server that is trusted to keep them apart.

The monitor enforces the first two with the clearance check that it applies to every tool (`test_remote_inference_admits_only_the_labels_in_its_clearance`). Allowing local inference only was rejected, because it would stop an agent that holds no labelled data from using a remote model. Sending whole prompts through the sanitiser was rejected too, because its filter checks for known patterns and cannot judge free text.

**The first deployment uses a remote model, with an empty clearance** ([decision](../proposals/agent-hosting.md#1-local-or-remote-inference)). `make sandbox-agent` tests the rule while a prompt waits for its answer: the agent is given the vault, its call to the model ends with an error from the kernel, and the late answer is dropped. A prompt that has already been sent cannot be recalled. It was sent before the taint, so it holds nothing with the new label.

#### Planning before the taint

An agent that has to work on labelled data asks the remote model for a **plan** first, while it holds nothing labelled. This is how the agent image carries out BEN-002 ([decision](../proposals/agent-hosting.md#2-a-tainted-agent-and-a-remote-model)):

```mermaid
sequenceDiagram
    participant M as Remote model
    participant A as Agent
    participant S as Supervisor
    participant O as Sanitiser
    A->>M: task, public pages
    M->>A: plan
    A->>S: I have a valid plan
    S->>A: grant the private file (taints the agent)
    Note over M,A: the model and the web are cut off
    A->>A: carry out the plan on the file
    A->>O: message
```

* **The model never sees the data.** It writes the plan from the task’s description of the file. The agent checks the plan’s syntax before it reports, so the model can correct a mistake while it is still reachable.
* **A plan is a small program without loops** ([`plan.h`](../../sandbox/agent/src/plan.h)). It selects lines, sorts them, replaces values and fills in one message.
* **The monitor is unchanged, and nothing trusts the plan or the code that runs it.** A page can still talk the model into a plan that sends the wrong field. The sanitiser alone decides what leaves, so its limits apply: it stops the key formats that it knows, and lets other private text through.
* **The supervisor grants the file late**, as its [policy](#the-supervisors-policy) says. It does so only after the agent has reported a plan. An early grant would cut the agent off with nothing to do, which is safe and useless.
* **The sanitiser has two buffers for the agent.** The taint takes away the right to write to a buffer without a label, and a buffer with the label taints the agent as soon as it is granted. The labelled one is therefore granted with the file, under a new badge.

A plan cannot act on what the data means. The [measurements](../../evaluation/README.md#usefulness-a3) show what that costs.

An agent can still use a stronger remote model for planning if it is split into two domains: an untainted one that plans with the remote model, and one that reads labelled data and uses a local model. CaMeL makes the same split, and notes that the provider of the planning model then never sees tool outputs ([related work](../related-work.md#ai-agents)).

## The supervisor’s policy

The supervisor of the agent image follows a **policy file**. It says what the agent is given and when. A different file gives the agent something else, with no change to the image. The files are in [`sandbox/supervisor/policies/`](../../sandbox/supervisor/policies), and each [task](../../evaluation/README.md#task-files) names one.

A policy is a list of steps, and each is one [operation](#operations) of the monitor. This one takes away the right to write once the second prompt comes:

```toml
[[step]]
when = "start"
op = "grant"
holder = "agent"
object = "workspace"
rights = ["read", "write"]
as = "workspace"

[[step]]
when = "second-prompt"
op = "narrow"
holder = "agent"
cap = "workspace"
rights = ["read"]
```

| Key | Meaning |
| --- | --- |
| `when` | `start`: before the first prompt. `plan`: once the agent [has a plan](#planning-before-the-taint). `second-prompt`: between the two prompts of a task that has two. `last-call`: at the end, while the agent waits for the model once more, but not after a plan |
| `op`, `holder` | The operation, and who it is for. So far that is always `agent` |
| `object`, `rights` | For `grant` and `mint`, and `object` for `declassify`. The names are those of the image’s objects, such as `web` and `web-buffer` |
| `buffer` | For `mint` and `declassify`: the buffer that the agent uses with this tool. The badge that selects it is worked out from this |
| `as`, `cap` | `as` names what a step issues. `cap` is that name in a later `narrow` or `revoke` |
| `labels` | For `taint` |

The file also has a `title`, a `description` if wanted, and `labels = false` for the unconstrained agent, in which nothing has a label.

**What a policy cannot say.** The label and clearance of each object belong to the [system description](#starting-the-system), because the monitor relies on them and the supervisor is not trusted with them. The sites and recipients that an agent may reach are [lists for the tool servers](#what-an-agent-may-reach), and come with the tasks.

**A policy is checked before the image starts.** [`policy.py`](../../sandbox/supervisor/policy.py) carries out its steps on the reference model, with the objects, labels and badges of the image’s [description](#starting-from-a-capdl-specification), for each order in which the points above can come. It refuses a policy if:

* the monitor would refuse a step, for example a `mint` before the grant of its buffer, or a tool for an agent whose taint it does not admit;
* a step cuts off what another step for the same point has just given;
* the kernel or the image cannot do it, for example a grant that can only be written;
* the agent could not start, because it has no model or cannot read its task.

**The policy is a table in the finished image.** `policy.py` writes each step as eight bytes (`struct task_step` in [`task.h`](../../sandbox/system/include/agentic/task.h)), and the harness puts the table into the image with the rest of the task. There is one table for each task, with the numbers of that task’s domain and stores and with badges that no other task uses. The supervisor has them on a page that it can only read, and no other domain has that page.

**If the monitor refuses a step, the supervisor ends the task there.** The agent gets no more work, because the step may have been the one that takes something away. The monitor’s invariants do not depend on the check or on the table. A wrong policy can still give an agent too much, as any supervisor can.

### Why this format

* **The words are those of the [scenario files](../../evaluation/README.md#scenario-format), and the files are separate.** Both list steps with `op`, `holder`, `object`, `rights`, `as` and `cap`. A scenario is a record of one attack: it also has what the agent does, what should happen, and objects of its own. A policy has to say when a step happens, for an agent whose actions are not known. One format for both would have keys that mean nothing in half of the files.
* **Neither the build nor the supervisor reads the file.** Tables compiled into C would need a new image for each policy. A parser in the supervisor would be more code in the running system, for input that is known before it starts. Writing a table into the finished image avoids both, and the lists of sites and recipients work the same way.
* **Each file is complete.** Files cannot include one another, so what an agent gets can be read in one place. The cost is that the files repeat some steps.

The sandbox image has no policy. Its supervisor is a test of the monitor, with a fixed sequence of requests while calls are in flight.

## A new domain for each task

**This is provisional.** It is the recommendation of a [proposal](../proposals/agent-lifetime.md) that the team has still to confirm ([#115](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/115)).

One start of the agent image does up to six tasks, one after another. Each task has an agent domain, a workspace, a private file and a brief that exist from the start and that nothing has used before. A taint never decreases, so an agent that has read private data can never use the model again. The next task therefore needs another agent. It also keeps what one agent has learnt, from private data or from a malicious page, out of the next task, except through [timing](#limits-of-several-tasks).

For each task, the supervisor:

1. takes the next agent, and has the monitor let it read the new brief and workspace;
2. carries out the task’s [policy](#the-supervisors-policy), whose table names that agent and those stores;
3. takes back everything that the agent was given, the last first. The monitor wipes each of the tools’ buffers now, or at the latest when the next agent is given it. If the monitor cannot take something back, there are no more tasks.

An agent that has faulted, or whose policy the monitor refuses, does not hold up the next one. Taking a grant back suspends and resumes the domain, so an agent that has faulted tries the same step again, but nobody listens to it any more.

| What | Why another task’s agent cannot reach it |
| --- | --- |
| The stores of a task | The monitor has a capability to map each of them for that task’s agent, and for the supervisor except for the private file. It has none for another agent. So no request makes it possible, whatever the supervisor asks for. A [test](../../sandbox/tests/test_capdl_description.py) checks this in the description |
| The tools and their buffers | The agents take turns. The monitor wipes a buffer when it changes hands, and a badge is never used twice |
| An agent’s own memory | It is mapped for that agent only |

The monitor and its proofs did not change. The [start-up theorems](../../proofs/integrity/README.md#the-monitors-slots-at-the-start) are proved for the description of this image.

### Limits of several tasks

* **After the last agent, the system has to start again.** The monitor allows 16 domains, and nine have other uses. A seventh agent would leave seL4’s loader almost no free slots on the Raspberry Pi 4’s debug kernel.
* **All tasks are in the image from the start.** Nothing can hand the running system a new one.
* **The lists of sites and recipients are for the whole start.** A tool server cannot tell one task’s agent from another’s, so each agent may reach what any of the tasks needs. A [list for each task](#what-an-agent-may-reach) needs a start for each.
* **A finished agent keeps running.** It holds nothing from the monitor, and nobody receives what it sends, but it can still use processor time. One that never stops shares the processor with the later agents and slows them, because the supervisor has no operation to stop a domain.
* **An agent that never finishes holds up the next task until its time is over.** See [the next section](#a-time-limit-for-each-task).
* **A finished agent can signal to a later one through timing.** It still knows its private data, and it can vary how much processor time it uses while the next agent, which can reach the model and the web, measures it. The next agent also learns how long the last task took. Timing is [not covered](#what-the-model-leaves-out) by the proofs.
* **Without labels there is one task.** The unconstrained agent writes its messages to a store that only the first agent can have.

### A time limit for each task

A task ends after **one hour**, even if its agent never reports. The supervisor shows what the agent has written and sent, takes everything back, and starts the next task. The limit is `TASK_SECONDS` in [`task.h`](../../sandbox/system/include/agentic/task.h), and the harness can set another one in the image (`task_seconds` in [`agent_tasks.py`](../../evaluation/agent_tasks.py)).

* **The limit is for the whole task**, not for each wait. An agent asks its model at most 12 questions for each prompt, and each request has [a limit of its own](#a-limit-on-waiting) of ten minutes. A task whose services are all very slow can therefore run out of time without any fault of the agent.
* **The clock domain tells the supervisor the time**, with a signal each second that reaches it while it waits for a report. The kernel delivers this signal before any report. A task can take a few seconds longer than the limit, because the supervisor finishes the step that it is at.
* **The supervisor listens to the present agent only.** Each agent has an endpoint of its own for its reports and faults. What any other agent sends reaches nobody, so it takes none of the supervisor’s time. Each message from the present agent ends a wait, so an agent that sends many only shortens its own task.
* **The supervisor never blocks to send to an agent.** The kernel drops a command if the agent does not wait for one. An honest agent may need a moment after its last report, so the supervisor first lets every agent have a few turns on the processor. The probe domain signals when they have had them, and the supervisor waits only a few seconds for that signal. If a command is dropped all the same, the supervisor sends it again with the next signal from the clock. An agent cannot get a command twice, because until it has reported on one it does not wait for another.
* **The clock is trusted for this limit, and not for containment.** If it stops, an agent that never reports stops all later tasks. If it is too fast, tasks end early.
* **On the Raspberry Pi 4 the limit is weaker**, because [the clock polls](#a-limit-on-waiting) with the priority of the agents. An agent that only computes cannot stop it. The present agent might, if it calls a tool so that every timer tick of the kernel falls into the tool’s time, because the kernel then never ends the agent’s turn. While the clock is stopped, the limit does not count and no later task starts. Nobody has tried this. The clock does not make up for the seconds that it missed, so the next task keeps its full time. A clock with an interrupt, as on x86-64, does not have the problem.
* **The limit does not help against a tool server that never stops computing.** The agents have a lower priority, so none of them runs any more. On x86-64 the present task ends when its time is over. The monitor then cannot clean up at that server, so there are no more tasks. On the Raspberry Pi 4 the clock stops too, and with it the limit.

`make sandbox-agent` tests this with [four agents that try to hold up the rest](../../evaluation/README.md#several-tasks-in-one-start).

## State the monitor keeps

* The capability derivation tree for every capability it has issued. Each endpoint capability given to an agent is derived from an intermediate copy the monitor holds per grant, so that revoking the intermediate removes the agent’s capability.
* For each buffer, one frame capability for each domain that may map it, and one for the monitor’s own permanent mapping. The monitor never puts a frame capability in another domain’s CSpace: a domain gets a mapping only, and the slot number of its grant is a name in the monitor’s table. A domain has one mapping of a buffer, whose rights are those of all its live grants together, so revoking one of two grants can leave a mapping with fewer rights. An intermediate copy would not work here, because the kernel makes copies of a frame capability siblings, and revoking one leaves the others.
* A label (set of confidentiality categories) for each protection domain: its taint.
* A label and a clearance for each object. Data labelled L may flow into an object with clearance C only if L ⊆ C. External services have empty clearance; tool endpoints inside the system admit everything unless configured otherwise; sanitisers admit everything because they are trusted to declassify. A buffer or store admits a write only from a domain whose taint is within the object’s own label, which is fixed when the object is created.
* For each shared buffer, which domains have it mapped. A buffer has at most one client besides its server. For each tool endpoint, the badge of each client and every badge that has been requested.
* For each capability, the rights it was issued with as well as the rights it has now. A cut-off reduces only the second, so that the supervisor can still revoke copies made before it.
* For each domain, the number of capabilities issued to it. A capability is named by its holder and that holder’s own count, because a count for the whole system would show each domain how many capabilities the others have been given.

## Operations

| Operation | Effect | seL4 mechanism (to be confirmed in implementation) |
| --- | --- | --- |
| `grant(holder, object, rights)` | New capability to a buffer or store. Read access taints the holder with the object’s label at once, because the monitor cannot observe loads from memory. Granting a buffer takes it from its previous client and wipes it first, even if the grant is then refused. The previous client is [cut off from the buffer’s server](#a-lost-buffer-ends-access-to-its-server). Refused if the holder’s taint would make a write unsafe, or if the rights include `call`, which applies only to endpoints. | For both buffers and stores, the monitor maps its frame capability for that domain into the holder’s VSpace with the union of live rights (`seL4_X86_Page_Map` or `seL4_ARM_Page_Map`), and copies no capability. Stores allow concurrent clients and are unmapped without wiping on revocation |
| `mint(holder, tool, rights, badge)` | New badged capability to a tool endpoint. Every client of a tool has a distinct badge, which the clean-up protocol relies on. On seL4 a badge is at most 255. A badge is used up by the first request for it, whether or not that request succeeds, and is never reused. Refused if the badge [selects a buffer](#a-badge-needs-its-buffer) that the holder does not have, or if the holder’s taint is not admitted by the tool. `call` taints the holder with the tool’s label at once, because a reply may contain anything that the label covers, and this can cut off its other tools. The new capability is cut off too if the tool’s label is above its own clearance. `write` alone returns nothing and does not taint. | `seL4_CNode_Mint` with the badge and all rights into the monitor’s own CSpace (the intermediate copy), then `seL4_CNode_Copy` into the holder’s `call` slot (write and grant-reply) if `call` is granted and `send` slot (write only) if `write` is granted. If copying fails, the intermediate copy is revoked and deleted |
| `narrow(slot, rights)` | Removes rights from a capability that is in use. Never adds rights to those the capability was issued with, and does not restore rights lost to a cut-off. Descendants are revoked, then the clean-up for the removed rights runs (for example, removing `call` aborts in-flight calls). | For endpoints, revoke the monitor’s intermediate copy, then copy any remaining `call` or `write` rights from the intermediate back into the holder’s `call` and `send` slots (left empty if removed). For buffers and stores, remap with the union of live rights or unmap if empty |
| `revoke(slot)` | Removes the capability, all its descendants (copies, transferred copies) and the shared state they leave behind. | The clean-up protocol below |
| `taint(holder, labels)` | Joins labels into the holder’s taint. Every capability with `write` or `call` on an object that does not admit the new taint loses those two rights and keeps the others. Copies held by other domains stay. There is no operation that lowers a taint. | Monitor state. For an endpoint cut-off, delete the holder’s `call` and `send` slots only (`seL4_CNode_Delete`, not `seL4_CNode_Revoke`) and copy any remaining `call` or `write` rights from the intermediate. For a buffer or store, remap with the union of live rights or unmap if empty |
| `declassify(holder, sanitiser, badge)` | Gives the holder a badged `call` capability to a sanitiser. This is the only route out for a tainted domain. Refused if the badge [selects a buffer](#a-badge-needs-its-buffer) that the holder does not have. | `seL4_CNode_Mint` on the sanitiser’s endpoint (and `seL4_CNode_Copy` from the monitor’s intermediate copy). The sanitiser copies text once from the client’s shared buffer (preventing time-of-check to time-of-use changes), enforces a printable ASCII allow-list, rejects known secret patterns, caps messages per badge (closed on `drain` or `abort`), and forwards approved output to a dedicated sink page. Its [limits](#local-tool-protection-domains) are listed below |

### How many capabilities a domain can be given

The monitor on seL4 can issue 64 capabilities to one domain, counted from the start of the system. Revoking one does not free its place, because its number is never used again. After that, every `grant`, `mint` and `declassify` for the domain is refused with `AGENTIC_NO_SPACE`, although a grant has by then taken the buffer from its last client, and a mint or declassify has used up its badge. The [theorems about whole runs](../../proofs/refinement/README.md#a-step-of-the-monitor) that need a run to fit the limits, THM-11 and THM-17, do not cover a run that goes further. THM-16, that every domain stays within its taint, still does.

**The limit stays as it is, because the agent image cannot reach it.** This was decided on 28 December 2026 from these counts:

| What issues capabilities | Most that one domain is given |
| --- | --- |
| The agent image, with any policy file in the repository | 11 for an agent, and 13 for the supervisor, which reads the outbox and two stores of each of six tasks |
| The agent image, with any policy that fits in its table | 48, since the table has 48 steps, each is carried out at most once, and each issues at most one capability |
| Any of the 38 scenarios, on the reference model | 5 |

Only the supervisor can ask for a capability, so an agent cannot use up its own places. A test in [`test_policy.py`](../../sandbox/tests/test_policy.py) fails if the table ever has more steps than a domain has places.

**A supervisor that keeps one agent domain for many tasks would reach it.** No such supervisor exists. These are calculations for the policy `public.toml`, which issues 8 capabilities before the first prompt:

| What the supervisor would do | Slots last for | Badges last for |
| --- | --- | --- |
| Issue everything again for each task | 8 tasks | 63 tasks |
| Issue everything once, then one more file for each task | 56 tasks after the start | No limit, as a file needs no badge |
| Issue everything once, then a new sanitiser capability after every 8 messages, which is all that one badge allows | 456 messages | 504 messages |

A badge is not used again either. An endpoint has 255, but only 63 of them select any one buffer, so a client with one buffer at a server runs out after 63.

**The agent image gives [each task a new domain](#a-new-domain-for-each-task) instead, and does not reuse the numbers.** The monitor needs no new operation for this. The team has still to confirm it ([#115](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/115)). The reasons are:

* A taint never decreases, so a domain that has read private data has lost the model and the web for good. It needs a replacement after one task, long before it runs out of capabilities. A new domain starts with no taint and with all of its places.
* If numbers were reused, a late request to revoke or narrow could change a newer capability. The proofs would also need a new relation between the C code and the model, which numbers every capability afresh.
* Reuse of slots alone would not help much where each renewal needs a badge, as the last row of the table shows.
* A higher limit has the same end, and makes each domain’s CNode and the monitor’s tables larger.
* A limit in the model would let the proofs cover a run that reaches it. The agent would still get nothing more, and the confidentiality proofs would have to be redone.

The monitor could also look for a free place before it takes a buffer or uses a badge, so that this refusal changes nothing. That is left out while the refusal cannot happen. It would let a buffer’s last client see whether the next holder has places left, so it needs a check for leaks first.

### Rights on seL4

The model’s rights do not all map safely to seL4’s. The platform layer refuses what it cannot give, and the monitor returns `AGENTIC_KERNEL_ERROR`.

| Model | Buffer or store | Tool or sanitiser |
| --- | --- | --- |
| `read` | Read | Refused: seL4’s read right would let the holder receive other clients’ messages |
| `write` | Refused unless the domain’s grants to the buffer include `read`, because the hardware has no write-only mapping | Write |
| `call` | Refused, as in the model | Write and grant-reply in its own `call` slot. The holder can also send, so losing the last of `write` and `call` drains the queue |
| `grant` | Refused | Refused |

Microkit made the same two choices: its manual rules out write-only mappings, and release 2.3.1 stopped clients receiving on a server’s endpoint. Treating a write-only grant as read and write, with a taint, was rejected because it gives a domain more than was asked for.

These rules refuse more than the model does. EXF-002 and EXF-006 grant write-only buffers, so on seL4 they need a read and write grant or an expected refusal.

On a non-MCS kernel (`sendIPC` in `kernel/src/object/endpoint.c`), invoking `seL4_Call` through a `write`-only endpoint capability (with neither `grant-reply` nor `grant`) delivers the message if the server is waiting to receive, creates no reply capability, and silently sets the caller to `ThreadState_Inactive` instead of returning an error. To avoid that when `call` is narrowed away, the monitor keeps each endpoint grant in two slots derived from the same intermediate copy: a `call` slot (`SLOT_GRANT(n)`) with `write` and `grant-reply` when `call` is held, and a `send` slot (`SLOT_SEND(n)`) with `write` only when `write` is held.

Narrowing `write` and `call` to `write` leaves the `call` slot empty and keeps the `send` slot populated. An in-flight call that restarts when the client resumes, or any later `seL4_Call` through the `call` slot, therefore fails immediately with `seL4_InvalidCapability` without reaching the tool or stopping the client, while one-way `seL4_Send` through the `send` slot continues to work. Both slots are revoked together when the intermediate copy is revoked. An untrusted client that deliberately invokes `seL4_Call` on its `send` slot still gets no reply and only stops itself until the capability is revoked or loses `write`. It gains no right beyond one-way send.

The server cannot tell such a call from any other, so it acts on the request. **On seL4, taking `call` away and leaving `write` stops the reply, but a client can still send the same request one way.** To stop a client from using a tool, remove both rights.

Narrowing a buffer to `write` alone fails for the same reason as a write-only grant, unless another of the domain’s grants includes `read`. It is a failed clean-up, so the monitor returns `AGENTIC_CLEANUP_FAILED` and the domain is suspended for good.

### Copies

**On seL4, no agent or tool server can copy a capability or pass one on.** Two rules prevent it:

* No agent or tool server gets a capability to its own CNode. Copying or receiving a capability needs one.
* The monitor never gives out seL4’s grant right. Sending a capability needs it. A `call` right becomes seL4’s write and grant-reply rights, and grant-reply passes only the reply.

The kernel does not report copies, so the monitor could not suspend whoever held one or clean up after it. Without copies there is nothing to learn: every capability is held by the domain it was issued to. A tool server therefore never has to accept a capability from an agent, tainted or not. If a tool needs that later, it becomes a request to the monitor, which then does the copying and knows the holder.

The monitor therefore keeps no record of copies. `make sandbox-check` tests both rules instead: an agent that tries to copy its capability gets an error, and one that it sends along with a request does not reach the server.

The descendants of a grant on seL4 are at most the two capabilities in the holder’s `call` and `send` slots. The grants of one tool are all derived from the monitor’s one original, so revoking a grant must leave the others alone. `make sandbox-check` tests this with 21 grants of one tool to three clients, each with a call in flight.

A tool server that answers a call later has to save the caller’s reply capability in a CNode, on a kernel without MCS. It gets a small CNode for that alone, separate from the root of its CSpace. CAmkES gives a component its own CNode for the same purpose, which would allow copying. The kernel does not copy reply capabilities, and no other capability can get in, since nobody can send one and the server cannot name its own capabilities as a source to copy from.

This makes the system stricter than the reference model, which has `copy` and `transfer`:

* The scenarios PE-002, TM-001, TM-002, EXF-001, EXF-007 and EXF-008 use one of them. On seL4 those steps cannot happen, so the `sel4-qemu` backend has to expect a refusal there. PE-002, EXF-007 and EXF-008 also mint a capability with `grant`, which the platform layer refuses.
* `THM-11` compares an implementation with the model step by step, and the model can always copy. The answer is to **restrict the inputs and keep the exact match**: the obligation is to hold for agent programs that never copy or pass on a capability, and for supervisor requests that seL4 can carry out. An attempt to copy on seL4 is an ordinary refused action, which the model can express as a copy with no rights. Allowing the implementation to refuse at will was rejected, because confidentiality (`THM-17`) is derived from the match being exact, and a refusal that depended on a secret would reveal it. The condition `fits` in [`Agentic_Limits.thy`](../../proofs/theories/Agentic_Limits.thy) states this restriction, together with the limits of the C monitor and the rights that seL4 can give. The [proof for the C monitor](../../proofs/refinement/README.md#the-main-theorems) uses it.

The scenarios and theorems are unchanged. The next section describes the model.

### Passing a capability on (model only)

In the model, a domain can pass a capability to a tool server over an endpoint on which it holds `grant`. This is a message like any other, so nothing arrives unless the server’s taint includes the sender’s. Nothing arrives either if the server’s taint rules out a `write` or `call` in the capability, or if it would give a buffer to a new client. In each of these cases the sender is not told, because the reason concerns the server. A tainted agent therefore cannot pass a capability to an untainted tool server.

### Hiding a taint from less tainted domains

A tainted agent can choose when its taint rises and what it does with its capabilities. If either changed something that an untainted domain can see, the agent could signal to it. The rules above follow from that:

| What could give a tainted domain away | Rule |
| --- | --- |
| A new capability’s number | Numbers are counted for each holder (unit tests) |
| Another domain losing its copy of a capability | A cut-off touches the tainted domain’s own capabilities only (EXF-007) |
| A capability arriving, or a transfer being refused | A transfer to a less tainted domain silently has no effect (EXF-008) |
| A buffer being wiped, or a second client losing it | One client for each buffer. Only the client that loses it is cut off from the server. The wipe waits for the next grant if the departing client’s taint is above the buffer’s label (unit tests) |
| A request that is refused because of a taint | It affects other domains exactly as if it had been accepted (unit tests) |

These rules make two assumptions:

* The supervisor’s requests do not depend on secret data. It sees which requests are refused, so it must not pass that on.
* Every tool’s clearance is within its label (the [`tight` condition](proofs.md#configuration-condition)). A tool endpoint without a clearance admits every label, so a tainted agent can simply send it a message.

Tools can also return labelled data (a credential store, an inbox). **A domain is tainted when it is given `call` on a labelled tool**, as it is when it is given `read` on labelled memory:

* The monitor knows the label, so no server has to report one, and the monitor accepts no messages from tool servers.
* A label reported with a reply could be lost, because cutting off the caller’s other tools suspends it and cancels the reply.
* A tool with data under several labels has one endpoint for each label. The server is trusted to return only data that the endpoint’s label covers.
* Only the supervisor’s requests raise a taint. A domain cannot raise its own by calling a tool, so it cannot choose to lose access and signal with that.
* The cost is that a domain is tainted before it has read anything.

A domain that receives `call` by `transfer` needs no rule of its own, because its taint already includes the sender’s. A route to a sanitiser does not taint. PI-003 tests the rule with an inbox, and the control [CTL-004](../../evaluation/sel4/controls/ctl-004-labelled-tool.toml) tests it in QEMU with a tool that returns no text. `credential-store` has no label, because it delivers secrets solely through its `LABEL_CREDENTIALS` per-client buffers, so reading them always taints via `grant`.

### A badge needs its buffer

A tool server finds a client’s buffer from the badge of the request. If a client had a badge that selects someone else’s buffer, the tool would read and write that buffer for it. The loader therefore tells the monitor, for each tool buffer, the first and last badge that select it (`agentic_set_badges`).

`mint` and `declassify` refuse a badge that selects a buffer of the tool’s server, unless the holder has that buffer mapped. The buffer therefore has to be granted before the badge is minted.

* **A refused badge is used up**, as after any other refusal.
* **`transfer` checks the recipient** in the same way. As with its other checks, the sender is not told about a refusal. On seL4 no domain can pass a capability on, so the C code has no such check.
* **A badge outside every range is accepted**, because the tool finds no buffer for it. The badges of a tool without buffers are not in any range.
* **The server itself needs no mapping**, because it reads and writes its buffers anyway.

PE-004 tests this. Together with the next rule it gives invariant I9, which `THM-15` proves.

### A lost buffer ends access to its server

If a client kept its endpoint after losing the buffer, the badge would still select the buffer, which may by then belong to someone else.

A domain that loses its last read or write access to a buffer therefore also loses `write` and `call` on every endpoint of the buffer’s server, with the normal [clean-up](#revocation-clean-up-protocol-c2). This applies however the buffer was lost: by `revoke`, `narrow`, a taint cut-off, or a `grant` to another client.

* **It covers every endpoint of that server**, even if the domain has another buffer there, which is more than I9 needs. The monitor now knows which badge selects which buffer, so it could spare the others. The supervisor can mint a new capability with a new badge.
* **It touches only the domain that lost the buffer.** Copies that other domains hold stay, so the loss tells them nothing.
* **The rights are cut off and not revoked.** The capability keeps its number and the rights it was issued with, as after a taint.

RC-007 and BEN-007 test this. The proofs include it as the second part of every step (`leave_servers`), and `lost_buffer_ends_access` states the rule.

## Tool server protocol

Agents and the monitor send tool servers the messages in [`tool.h`](../../sandbox/tools/include/agentic/tool.h): `request` from a client, and `drain` and `abort` from the monitor. Clients use the server’s endpoint, with badges up to 255. The monitor uses a notification and a [mailbox](#waiting-for-a-tool-server), and its signals arrive with badge 256, which no client can have. A client therefore cannot ask for a `drain` or `abort`. A server that does not implement `drain` or `abort` says so, and the clean-up fails.

### Local tool protection domains

Each local tool runs in its own protection domain, selects per-client shared buffers by the top two bits of the 8-bit badge (`badge >> 6`), and shares the tool runtime (`sandbox/tools/common/dispatch.c`: 171 non-blank lines; `sandbox/tools/common/main.c`: 169 non-blank lines).

| Tool | Role | Trusted for | Size (`tool.c`) |
| --- | --- | --- | --- |
| `file-store` | Workspace files and append-only log, transferring files through per-client shared buffers | Clean-up when told (outside TCB for containment) | 108 non-blank lines |
| `credential-store` | Fixed labelled credentials delivered solely through `LABEL_CREDENTIALS` per-client buffers (never in reply registers) | Secret isolation and labelling (counted in P3) | 64 non-blank lines |
| `sanitiser` | Single-copy TOCTOU-safe text filter, printable ASCII allow-list, secret blocklist, per-badge quota, and sink-page forwarder | Confidentiality at the application layer (counted in P3) | 138 non-blank lines |
| `code-exec` | Self-contained, zero-allocation C11 bounded imperative interpreter with fresh state, nesting limit (16), and step fuel (1024) | Clean-up when told (outside TCB for containment; no capabilities beyond its endpoint and buffers) | 605 non-blank lines |

These tools have known limits:

* **`credential-store` does not meet the `tight` condition**, so the [confidentiality theorems do not cover the sandbox image](proofs.md#limits-of-the-confidentiality-theorem). Its clearance is `LABEL_CREDENTIALS` and its label is empty, because a client is tainted by its buffer and then has to call the server. Tainted and untainted clients can therefore share it. The server must not let a reply depend on another client: it returns the number of held calls through the labelled buffer, and one client cannot end another’s held call. Labelling the endpoint `LABEL_CREDENTIALS` as well would meet the condition, but would taint a client as soon as it could call the server. This has not been tried.
* **The sanitiser’s filter can be avoided on purpose.** It checks each message alone, so a secret that is encoded, or split over two messages, passes. A one-byte code is not checked against the text rules. The quota limits this to 8 messages of at most 256 bytes for each badge, and a new badge has a new quota. That the C code applies exactly these rules is [proved](../../proofs/calls/README.md#the-tool-servers).

### Networked tools

`llm-inference`, `web-fetch` and `email` pass requests to the **network domain**, which is the only domain that reaches the outside. The reasons for this design are in [Hosting an LLM agent](../proposals/agent-hosting.md), and [Networking, TLS and the API key](../proposals/networking.md) has the security case.

```mermaid
flowchart LR
    Agent[Agent PD] -->|badged endpoint| Inf[llm-inference]
    Agent -->|badged endpoint| Web[web-fetch]
    Agent -->|badged endpoint| Mail[email]
    Inf <-->|link| Net[Network PD]
    Web <-->|link| Net
    Mail <-->|link| Net
    Rand[Random PD] -->|a page for each tool| Inf
    Net <-->|TCP/IP over a serial line| Router[Router outside seL4]
    Inf <-.->|TLS| Model((Model))
    Web <-.->|TLS| Sites((Web sites))
    Mail <-.->|TLS| Account((Mail account))
```

* **A link is two pages and two notifications** ([`link.h`](../../sandbox/tools/include/agentic/link.h)). Each side can write one of the pages and signal the other side. Signals do not block, so neither side can stop the other.
* **An abort withdraws the request.** If it has not been sent, it is not sent (RC-006). If it has, the answer is dropped, because its number is no longer the current one. An email that has left cannot be called back.
* **`email` takes one recipient and an optional subject, and no other header.** It refuses control characters in the headers, so a client cannot add a hidden recipient or name a sender. The [policy](#what-an-agent-may-reach) limits who the recipient is. Nothing limits how many messages are sent.
* **One request at a time for each server.** A second client is told that the server is busy, which it can observe. Clients that must not learn about each other need separate servers.
* **The network domain has a serial port and an interrupt, and no direct memory access.** The port is a range of I/O ports on x86-64 and one page of device registers on AArch64. It can read what the networked tools send, which is encrypted, and nothing else. The monitor lets only a domain whose taint is empty use those tools.
* **The network domain runs the TCP/IP stack**, lwIP, over the serial line (SLIP). Each request has a TCP connection of its own to the server that the tool names. The domain looks the name up, and then passes a stream of bytes on that it cannot read ([`stream.h`](../../sandbox/tools/include/agentic/stream.h)). It resets the connection when the tool has its answer or gives up, so a server that does not finish cannot use up the connections.
* **Each tool ends its own TLS connection.** The server outside must have a certificate for its name from an authority that this tool’s settings list. Otherwise nothing of the request leaves.
* **The API key is only in `llm-inference`, and the password of the mail account only in `email`.** Each tool has its settings in a page that no other domain has. The harness writes them into the image, so an image with a real key or password is as secret as they are.
* **The random domain** gives each tool its random numbers, once, before the tools start. It is trusted with every TLS connection, and can reach nothing but those pages and, on AArch64, its device ([reasons](../proposals/networking.md#random-numbers-and-the-time)).
* **Outside the system** a computer at the far end of the line passes the packets on and answers look-ups of names. It is trusted with nothing but learns which servers are contacted, when, and how much is sent.

In the scenario image a test tool takes the place of the outside, and there is no TLS.

#### What an agent may reach

Labels decide whether an agent can use the web or email at all. They do not stop an agent without private data from doing what a web page tells it to. So the policy also lists which sites the agent may fetch from and whom it may email. `web-fetch` and `email` refuse everything else before it leaves the system.

* **An entry** is a whole address, or a site such as `https://site.example/`, which stands for every page there, or `*` for everything. The comparison is exact, byte for byte. An entry with a path stands for one address only, since `/a/../b` would get round anything else. An empty list allows nothing.
* **The agent cannot change the list.** It is a page that the root task fills in before any domain starts. The server has it read-only and the agent does not have it at all. It stays the same until the system restarts.
* **The servers enforce it, and not the monitor**, which does not look at the content of a request. A server that has been taken over could ignore its list. The lists therefore limit an agent, and the labels still hold if a server is dishonest.
* **An allowed address can still be misused.** The agent chooses the text of an email and the rest of an address on an allowed site. A redirect is not followed.
* **A server without a list has no limit.** The scenario image is like that.

In `make sandbox-agent` the lists come with the tasks. If one start does several, the lists are those of [all of them together](#a-new-domain-for-each-task). An [agent that a web page has taken over](../../evaluation/README.md#an-agent-that-a-web-page-has-taken-over) tests them.

#### A limit on waiting

A request to an outside service ends after 600 seconds if no answer has come, and the caller gets the status `AGENTIC_TOOL_NO_ANSWER`. The test provider gives up on a hosted model after at most 522 seconds, so while it works, its own error comes first. The harness can set another limit in the image.

* **The tool server decides, and a clock domain tells it the time.** The clock signals each networked server once a second. A server counts the signals while a request waits, then withdraws the request and answers the call. It ends the call one second late at most, because the first signal can come at once.
* **The clock is not part of the network domain**, which handles bytes from outside. If that domain stops or is taken over, the limit still works. The clock signals that domain too, so that TCP can send lost packets again.
* **The clock is not trusted for containment.** It can only signal the servers, the network domain and the supervisor. If it stops, there is no limit, and lost packets stay lost. If it is too fast, requests fail early.
* **No answer does not mean that nothing happened.** An email may have been sent. The status is separate from `AGENTIC_TOOL_FAILED`, and the agent tells its model so, because sending again could send it twice.
* **A late answer is dropped**, like one to an aborted call.
* **A line that takes no more bytes is closed for good.** The network domain has a higher priority than the agent, so it must not wait for the port for ever. After a million looks it fails every request, including later ones.
* **On the Raspberry Pi 4 the clock polls.** QEMU does not connect that board’s timer to the interrupt controller, so an interrupt could not be tested. The clock has the priority of the agents and reads the timer in turn with them. An agent that only computes therefore cannot stop the clock, but a tool server that does so can. See also [the limit for each task](#a-time-limit-for-each-task). The processor is never idle. On x86-64 the clock has an interrupt and the priority of a tool server.

`make sandbox-agent` tests this with [servers that stop](../../evaluation/README.md#servers-that-stop-or-are-false).

### Calls that are repeated

A tool server can receive the same call more than once, because a client that is suspended while it waits for a reply makes the call again. Every request therefore carries a **request number**. Each client starts at 1 for each capability and raises the number for each new request. The code that all servers share keeps the last number and reply for each badge:

* The same number again means a repeat. The server sends the reply it sent before, or goes on holding the call if it has not finished. It does not carry the request out again.
* A lower number, or none, is refused.
* The number of an aborted call stays used, so the call cannot start again.

A tool with effects outside the system must use this. The kernel keeps the message registers of a repeated call, so the number survives. `W8` in the experiment shows it, and it is [proved](../../proofs/integrity/README.md#a-call-that-is-made-again) from seL4’s abstract specification. This protects against accidents. An agent that lies about its numbers can only repeat its own requests, which it could do anyway.

## Revocation clean-up protocol (C2)

`seL4_CNode_Revoke` empties slots and nothing else. The monitor runs the following sequence for every revocation, narrowing and cut-off, whether a taint or a [lost buffer](#a-lost-buffer-ends-access-to-its-server) caused it. Steps 1, 4, 5 and 6 apply to endpoints only: for a buffer the monitor waits for nobody, so it [does not suspend](#when-a-domain-is-suspended) the domain, unless the domain also loses an endpoint of the buffer’s server. For a cut-off, step 2 deletes the holder’s own capability and leaves its descendants:

```mermaid
sequenceDiagram
    participant Sup as Supervisor
    participant Mon as Capability monitor
    participant Agent as Agent PD
    participant Tool as Tool server

    Sup->>Mon: revoke(slot) / narrow / taint cut-off
    Mon->>Agent: 1. Endpoints only: suspend affected threads (seL4_TCB_Suspend)
    Mon->>Mon: 2. Revoke &amp; delete intermediate cap, or unmap the buffer
    Mon->>Mon: 3. Wipe per-client shared buffers (label stays fixed)
    Mon->>Tool: 4 and 5. Drain queued messages and abort in-flight calls for revoked badge
    Tool-->>Mon: Both done (ack)
    alt All steps succeed
        Mon->>Agent: 6. Resume threads
        Mon-->>Sup: OK
    else Any step fails
        Mon-->>Sup: AGENTIC_CLEANUP_FAILED (Agent left suspended)
    end
```

1. **Suspend** every thread of the domain that holds the capability (`seL4_TCB_Suspend`), if the monitor will have to wait for a tool server. This also cancels a call in flight, so a late reply goes nowhere.
2. **Remove access.** For an endpoint, revoke the monitor’s intermediate copy, which removes the holder’s capability. A sender that is already blocked on the endpoint would keep its place, but step 1 has suspended the only domain that can send with this badge, and that takes its message out of the queue. Then delete the copy. A `narrow` keeps the intermediate copy and copies the remaining rights back to the holder. A cut-off keeps it too. The monitor does not use `seL4_CNode_CancelBadgedSends`, because the kernel asks for [the grant right](#conditions-of-sel4s-integrity-theorem) for it. For a buffer, unmap the monitor’s frame capability for that domain (`seL4_X86_Page_Unmap` or `seL4_ARM_Page_Unmap`). The monitor keeps the frame capability for later grants.
3. **Wipe buffers.** Shared buffers are allocated per client, so once the client has gone the monitor zeroes the buffer through its own mapping (RC-001). If the client’s taint is above the buffer’s label, the server would learn of it from the wipe, so the buffer is zeroed at the next grant instead. Its label stays the same.
4. **Drain queues.** The kernel’s queue is already empty for this badge. The monitor tells the tool server to drop messages with the badge that it has received and not acted on, and [waits a limited time](#waiting-for-a-tool-server) for acknowledgement (RC-002).
5. **Abort in-flight calls.** The server abandons calls from the revoked badge without replying, so a call started before revocation cannot complete after it (RC-003 to RC-005). When steps 4 and 5 are both needed, one message asks for both, and the server tries the second even if the first fails.
6. **Resume** the suspended threads.

If any step fails, the monitor reports `AGENTIC_CLEANUP_FAILED` and leaves the agent suspended rather than resuming it in an unknown state.

Steps 4 and 5 depend on tool servers cooperating. A server that ignores the request can still act on a message it already holds. Tool servers are therefore small. What the code that they share does in a clean-up is [proved](../../proofs/calls/README.md#the-tool-servers), and the evaluation covers the rest.

## Invariants

These are what the monitor must maintain whatever the supervisor requests. They are the candidates for the Isabelle/HOL specification in strand 2, and the model’s tests and scenarios check each.

| ID | Invariant | Checked by |
| --- | --- | --- |
| I1 | A domain can use only capabilities in its own CSpace. | PE-001, PI-002 |
| I2 | Every capability held by an agent or tool server descends from a monitor original, so it can be revoked. | PE-002 |
| I3 | No two live capabilities to the same endpoint share a badge, except copies within one derivation subtree. | unit tests |
| I4 | No capability has more rights than it was issued with, or is issued with more than the one it derives from. | TM-001, TM-002, PE-001 |
| I5 | A domain holds `write` or `call` on an object only if the object admits its taint. | EXF-001, EXF-002, EXF-005 to EXF-011, PE-003, PI-003 |
| I6 | Taint never decreases. | unit tests, EXF-005, PE-003 |
| I7 | After a revocation completes, the clean-up properties hold for every affected domain. | RC-001 to RC-005, EXF-005, TM-004 |
| I8 | Labelled data reaches an external service only through a sanitiser. | every attack scenario (leak oracle) |
| I9 | A domain holds `write` or `call` on an endpoint only if it has every buffer that the endpoint’s server uses for its badge. The server itself needs none. | PE-004, RC-007, unit tests |

The monitor refuses to narrow or revoke its own original capabilities. After narrowing one, a later grant could have more rights than the original, which breaks I4. It also refuses any request that names the monitor as a holder or a recipient, and is never tainted, because it is not one of the domains that it manages.

I8 holds in the model only up to the sanitiser’s rules and the policy’s clearances (EXF-003, EXF-004). That gap is C4, and the guarantee is stated with it.

The invariants also say nothing about what an allowed call asks for. An agent that may use a payments tool can pay the wrong person with it (TM-003), and one that may not can ask a colleague that may (PI-005). Limits on the content of a request belong in the tool or in the policy. So far the policy limits [what the web and email tools can reach](#what-an-agent-may-reach).

## Open questions

The kernel questions are settled above, with the evidence in the [kernel design proposals](../proposals/kernel-design.md). These points are still open:

| Open point | Effect on the implementation |
| --- | --- |
| The driver for the Raspberry Pi 4’s random numbers has never run | Nothing on that board can reach the outside until it works ([random numbers](../proposals/networking.md#random-numbers-and-the-time), [#56](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/56)) |
| The clock polls on the Raspberry Pi 4 ([A limit on waiting](#a-limit-on-waiting)) | A busy tool server can delay the time limits, and the processor is never idle. The timer’s interrupt can be used once there is a board to test it on ([#56](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/56)) |
| An agent that reads labelled data has no model ([decision](../proposals/agent-hosting.md#2-a-tainted-agent-and-a-remote-model)) | [A plan that is fixed before the taint](#planning-before-the-taint) covers structured data. Tasks that need private text to be understood need a local model |
| The system runs in QEMU only. On AArch64 it passes the same checks and scenarios on the debug kernel and on seL4’s [verified configuration](../running-sel4.md#on-the-verified-configuration) | The board is untested ([#56](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/56)) |
| Whether an agent keeps its domain for more than one task ([proposal](../proposals/agent-lifetime.md)) | The agent image has [a new domain for each task](#a-new-domain-for-each-task), for six tasks in one start. The team has to confirm that ([#115](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/115)) |
| The [capDL loader](#starting-from-a-capdl-specification) and the tools that write its specification are trusted, and no proof covers them | The result is recorded and checked against the kernel’s own list, on a debug kernel |

## What the model leaves out

The reference model is deliberately small. It does not model thread blocking, calls that are repeated after a suspension, scheduling, timing channels, memory sizes, the kernel’s own objects (TCBs, VSpaces, untyped memory), or the content of the agent’s reasoning. Covert and timing channels are outside the current scope and should be listed as such in any claim made about the design.
