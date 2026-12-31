# The C proofs and seL4 together

`THM-18` says that the C monitor keeps secrets on any kernel that meets six conditions. It is proved in [`proofs/refinement/`](../refinement/README.md), from the C code. [`proofs/integrity/`](../integrity/README.md) proves the six conditions of seL4’s abstract specification. Each side needs a large library of its own: AutoCorres2 for the C code, and [l4v](https://github.com/seL4/l4v) for seL4. This session loads both, so that Isabelle puts the one result into the other.

```bash
make check-joined    # needs Docker, 16 GB of memory
```

This runs `make check-integrity` first, which takes up to an hour the first time. Then it checks AutoCorres2 and the C proofs again, on top of l4v, which takes about 15 minutes on four cores. CI does the same each night, in an [Isabelle with later soundness fixes](../../docs/spec/proofs.md#soundness-bugs-in-isabelle2025-2). Run `make check-joined` before you merge a change here.

| File | Purpose |
| --- | --- |
| `Agentic_Both_Sides.thy` | Loads both sides, and proves nothing itself |
| `proof/Agentic_Set_Aside.thy` | A kernel that says nothing of the messages at some objects still meets the six conditions |
| `proof/Agentic_Joined.thy` | The confidentiality theorem |
| `proof/Agentic_Joined_Covers.thy` | [The theorem covers whatever programs do](#what-programs-do-on-sel4) |
| `proof/Agentic_Joined_Example.thy` | An example that meets every hypothesis |
| `proof/Agentic_Joined_Learning.thy` | [What programs learn from seL4](#what-programs-learn-from-sel4) |
| `prepare.py` | Makes the copy of AutoCorres2 that can be loaded beside l4v |
| `ROOT` | The two sessions. `proofs/library_imports.py` fixes their text |

## What is proved

| Theorem | Meaning |
| --- | --- |
| `c_sel4_follows` | seL4 with the tool servers (`sel4_served`), as the kernel under the C monitor, meets all six conditions of `THM-18`, for every system and all programs |
| `sel4_confidentiality` | So confidentiality holds for the C monitor on seL4. The hypotheses are those of `THM-17`, about runs of the monitor and seL4 together. No condition on the kernel is left |
| `sel4_confidentiality_nonvacuous` | Its hypotheses can hold: the C monitor has set up a table with a buffer and a sanitiser, and seL4 is in a state that shows it. In this run the agent takes one step, and the event that covers it is part of the run |
| `programs_covered`, `request_covered` | [Whatever programs do](#what-programs-do-on-sel4), it is part of a run that `sel4_confidentiality` is about |
| `same_next_step` | [What a program finds in memory](#what-programs-learn-from-sel4) is the same in two runs with different secrets, so its next step can be the same too |

`sel4_confidentiality` is not a registered theorem. What it assumes is in [the list for `THM-18`](../../docs/spec/proofs.md#everything-that-is-still-assumed).

## What programs do on seL4

`sel4_confidentiality` is about runs of events. It would say little if a program on seL4 could do something that is no event, because such a run would not be covered. `programs_covered` says that this cannot happen:

* `reached` describes a state after a run that meets the hypotheses of `sel4_confidentiality`.
* `program_steps` is every step between two requests: of any domain, of the server of any tool, and of the monitor’s own thread.
* From a state that is `reached`, any number of these steps leads to another one. The run is then longer, with an event for each step of a domain or a server.

`start_covered` says that such a run can start, and `request_covered` that a request of the supervisor makes it longer too. The conditions on a request are those of `THM-17`: it fits the monitor’s limits, and no platform call fails.

Two things had to be found out for this:

* **`buffers_by_grant` is now proved** (`buffers_only_by_grant`). It was an assumption of the proofs about seL4: the core maps a buffer for writing only while the domain has a grant with that right. The C proof’s relation between the monitor’s tables and the platform gives it, and both are now in one session.
* **Calls that wait at a sanitiser.** In the C proof a sanitiser answers at once, so no message ever waits there. On seL4 the call waits until the sanitiser runs. The theorem did not cover a run from that moment on. `c_sel4` now sets these messages aside (`set_aside`): it allows any of them, and the theorem says nothing about what waits at a sanitiser.

What is assumed here:

* **No domain has a grant when the monitor starts** (`start_covered`). The boot task gives none. `filled` then keeps every grant in a slot that `core.c` has counted, whatever is requested later.
* **The numbers mean the same on both sides** (`same_numbers`). This states what a reader had to work out before: which number stands for which domain, tool, buffer and store. It is still a person who checks it for an image.
* **A server writes only to its own buffers**, its requests to the kernel change at most one shared page each (`server_writes`), and no virtual processor is active (`no_vcpu_active`), as in [`proofs/integrity/`](../integrity/README.md#tool-servers). A step of a program may write to several shared pages. It is then several events, one for each page (`domain_step_events`, `server_step_events`).
* **What a program is told is only recorded.** The theorem finds a program and an event for each step. The kernel state’s record of what programs have been told is then what the event says. So `programs_covered` is about what programs change, and not about what they learn. [The next section](#what-programs-learn-from-sel4) is about that.
* **The programs depend on the run.** `sel4_confidentiality` compares two runs with the same programs and events. `programs_covered` finds them for one run, and does not say that a second run with other secrets would have the same ones. [Why not](#why-two-whole-runs-are-not-compared) is explained below.

## What programs learn from seL4

`Agentic_Joined_Learning.thy` compares two runs of the C monitor on seL4 that meet the hypotheses of `sel4_confidentiality`, and so may hold different secrets. It is about a domain that has its turn at the end of both, and whose taint is within what the observer may see.

| Theorem | What is proved |
| --- | --- |
| `read_by_grant`, `read_within_taint` | A domain can read a buffer that is not its own only with a grant to read it. The label of that buffer is then within the domain’s taint |
| `same_sight_in_both` | So the program finds the same in all the memory that it can read, shared pages included |
| `same_next_step` | Whatever the program does next in one run, it can do in the other. It writes the same, and finds the same again afterwards |
| `same_next_step_nonvacuous` | The hypotheses can hold together. Both runs are the same one in this example, and the agent has no access to the buffer yet, so it does not show the theorem at work on two different secrets |

What the kernel puts in a program’s registers is the subject of [`domain_learns`](../integrity/README.md#what-a-program-learns-from-sel4), about one run.

What `same_next_step` assumes, besides the hypotheses of `sel4_confidentiality`:

* **What is the domain’s own is the same in both runs** (`own_same`): its address space, and all memory it can read that is not a shared page. Its registers are the same too.
* **No access is for writing alone** (`reads_mapped`). The hardware has no such mapping: memory that a program can write to, it can also read. `platform_sel4.c` [refuses such a request](../../docs/spec/sandbox.md#rights-on-sel4), but this is not proved.
* **The core’s wording for the contents of a page loses nothing** (`wording_tells`). The C proof knows a page’s contents as a string. If two pages with different bytes had the same string, the theorem could not tell them apart.
* **Every grant is in a slot that the core has counted** (`filled`), and **the numbers mean the same on both sides** (`same_numbers`). `programs_covered` keeps the first.

### Why two whole runs are not compared

The theorem we would like says: for any two runs of real programs on seL4 with different secrets, an observer sees the same. `same_next_step` is one step of its proof. These parts are missing, and we don’t claim the theorem without them:

* **The schedule.** seL4 decides who runs from the state of every thread. A thread with a secret can wait or not wait, and so change whose turn comes next. In both runs the schedule would have to be assumed the same, as `THM-17` does. seL4’s own confidentiality theorem avoids this with fixed time slices, which our image does not use.
* **What the monitor does to a waiting thread.** Suspending and resuming a domain can make its thread repeat a request. The event for this step does not record that the program could notice.
* **The kernel’s answers in two runs.** `domain_learns` lists the possible answers in one run. For two runs, the slots and the waiting messages of the domain would have to be shown the same first.
* **One model program for both runs.** `programs_covered` builds a program from what happened in one run. The same one would have to fit both.
* **The registers when the processor looks for an interrupt.** [l4v’s model](../integrity/README.md#a-gap-in-the-model-of-interrupts) lets them change to anything, so in that model a program could be told a secret at that moment. No theorem about whole runs can hold until l4v’s definition is corrected, or the correction is assumed.

## How both libraries fit into one session

Isabelle names a constant after its theory, and leaves the session out. Two theories with the same name cannot meet, and AutoCorres2 and l4v share some names. `prepare.py` changes a copy of AutoCorres2:

* **Seven theories get a new name**, with `AC2_` in front, such as `AC2_WordSetup`. l4v has theories with the same names and other contents.
* **`Word_Lib` is l4v’s.** AutoCorres2 comes with another copy of this library, which differs in a few lemmas. Its summary theory, `Word_Lib_Sumo`, is kept as `AC2_Word_Lib_Sumo`, because l4v’s version of it loads more.
* **`L4V_ARCH=AARCH64` means `ARM64` to AutoCorres2.** The two use different names for the same architecture. This changes one line of ML.
* **One proof is a step shorter.** It is of a lemma about 32-bit words (`mapping_two_power_16_64_inequality`). l4v gives Isabelle’s simplifier more rules, so the first step already ends it.

No statement changes. The session `Agentic_seL4_Refinement`, and what [`proofs/calls/`](../calls/README.md) proves, still use AutoCorres2 as released.
