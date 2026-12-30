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
| `prepare.py` | Makes the copy of AutoCorres2 that can be loaded beside l4v |
| `ROOT` | The two sessions. `proofs/library_imports.py` fixes their text |

## What is proved

| Theorem | Meaning |
| --- | --- |
| `c_sel4_follows` | seL4 with the tool servers (`sel4_served`), as the kernel under the C monitor, meets all six conditions of `THM-18`, for every system and all programs |
| `sel4_confidentiality` | So confidentiality holds for the C monitor on seL4. The hypotheses are those of `THM-17`, about runs of the monitor and seL4 together. No condition on the kernel is left |
| `sel4_confidentiality_nonvacuous` | Its hypotheses can hold: the C monitor has set up a table with a buffer and a sanitiser, and seL4 is in a state that shows it. In this run the agent takes one step, and the event that covers it is part of the run |
| `programs_covered`, `request_covered` | [Whatever programs do](#what-programs-do-on-sel4), it is part of a run that `sel4_confidentiality` is about |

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
* **A server writes only to its own buffers**, and each step meets `one_page` and `no_vcpu_active`, as in [`proofs/integrity/`](../integrity/README.md#what-a-domain-writes-to-shared-memory).
* **What a program is told is only recorded.** The theorem finds a program and an event for each step. The kernel state’s record of what programs have been told is then what the event says. That seL4 tells a program no more is [proved in part](../integrity/README.md#what-a-domain-can-do-between-requests), and not joined to this. So `programs_covered` is about what programs change, and not about what they learn.
* **The programs depend on the run.** `sel4_confidentiality` compares two runs with the same programs and events. `programs_covered` finds them for one run, and does not say that a second run with other secrets would have the same ones.

## How both libraries fit into one session

Isabelle names a constant after its theory, and leaves the session out. Two theories with the same name cannot meet, and AutoCorres2 and l4v share some names. `prepare.py` changes a copy of AutoCorres2:

* **Seven theories get a new name**, with `AC2_` in front, such as `AC2_WordSetup`. l4v has theories with the same names and other contents.
* **`Word_Lib` is l4v’s.** AutoCorres2 comes with another copy of this library, which differs in a few lemmas. Its summary theory, `Word_Lib_Sumo`, is kept as `AC2_Word_Lib_Sumo`, because l4v’s version of it loads more.
* **`L4V_ARCH=AARCH64` means `ARM64` to AutoCorres2.** The two use different names for the same architecture. This changes one line of ML.
* **One proof is a step shorter.** It is of a lemma about 32-bit words (`mapping_two_power_16_64_inequality`). l4v gives Isabelle’s simplifier more rules, so the first step already ends it.

No statement changes. The session `Agentic_seL4_Refinement`, and what [`proofs/calls/`](../calls/README.md) proves, still use AutoCorres2 as released.
