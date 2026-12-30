# The C proofs and seL4 together

`THM-18` says that the C monitor keeps secrets on any kernel that meets six conditions. It is proved in [`proofs/refinement/`](../refinement/README.md), from the C code. [`proofs/integrity/`](../integrity/README.md) proves the six conditions of seL4’s abstract specification. Each side needs a large library of its own: AutoCorres2 for the C code, and [l4v](https://github.com/seL4/l4v) for seL4. This session loads both, so that Isabelle puts the one result into the other.

```bash
make check-joined    # needs Docker, 16 GB of memory
```

This runs `make check-integrity` first, which takes up to an hour the first time. Then it checks AutoCorres2 and the C proofs again, on top of l4v, which takes about 15 minutes on four cores. CI does the same each night, in an [Isabelle with later soundness fixes](../../docs/spec/proofs.md#soundness-bugs-in-isabelle2025-2). Run `make check-joined` before you merge a change here.

| File | Purpose |
| --- | --- |
| `Agentic_Both_Sides.thy` | Loads both sides, and proves nothing itself |
| `proof/Agentic_Joined.thy` | The theorems below |
| `proof/Agentic_Joined_Example.thy` | An example that meets every hypothesis |
| `prepare.py` | Makes the copy of AutoCorres2 that can be loaded beside l4v |
| `ROOT` | The two sessions. `proofs/library_imports.py` fixes their text |

## What is proved

| Theorem | Meaning |
| --- | --- |
| `c_sel4_follows` | seL4 with the tool servers (`sel4_served`), as the kernel under the C monitor, meets all six conditions of `THM-18`, for every system and all programs |
| `sel4_confidentiality` | So confidentiality holds for the C monitor on seL4. The hypotheses are those of `THM-17`, about runs of the monitor and seL4 together. No condition on the kernel is left |
| `sel4_confidentiality_nonvacuous` | Its hypotheses can hold: the C monitor has set up a table with a buffer and a sanitiser, and seL4 is in a state that shows it. This run ends before the first request |

`sel4_confidentiality` is not a registered theorem. What it assumes is in [the list for `THM-18`](../../docs/spec/proofs.md#everything-that-is-still-assumed).

## How both libraries fit into one session

Isabelle names a constant after its theory, and leaves the session out. Two theories with the same name cannot meet, and AutoCorres2 and l4v share some names. `prepare.py` changes a copy of AutoCorres2:

* **Seven theories get a new name**, with `AC2_` in front, such as `AC2_WordSetup`. l4v has theories with the same names and other contents.
* **`Word_Lib` is l4v’s.** AutoCorres2 comes with another copy of this library, which differs in a few lemmas. Its summary theory, `Word_Lib_Sumo`, is kept as `AC2_Word_Lib_Sumo`, because l4v’s version of it loads more.
* **`L4V_ARCH=AARCH64` means `ARM64` to AutoCorres2.** The two use different names for the same architecture. This changes one line of ML.
* **One proof is a step shorter.** It is of a lemma about 32-bit words (`mapping_two_power_16_64_inequality`). l4v gives Isabelle’s simplifier more rules, so the first step already ends it.

No statement changes. The session `Agentic_seL4_Refinement`, and what [`proofs/calls/`](../calls/README.md) proves, still use AutoCorres2 as released.
