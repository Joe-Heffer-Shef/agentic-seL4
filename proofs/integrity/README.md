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
| `may_enter_witness` | The conditions can hold: the kernel’s initial state in l4v meets them, for a party that has nothing yet |

`kernel_entry_integrity` holds for every state that satisfies `may_enter`: the kernel’s own invariants, the three rules, and that nobody controls the scheduler’s domains.

## What is not proved

* **That the running sandbox keeps the rules.** `make sandbox-capabilities` tests them on the kernel’s own list, on x86-64 and on AArch64, with debug kernels. No proof connects that list to `authority`, which is what l4v reads from the kernel’s state.
* **A run of many steps.** The theorem is about one entry into the kernel. Between entries a program changes only the pages that its page tables let it write, which is not stated here.
* **A state with an agent in it.** The example has no thread but the idle one.
* **That secrets stay secret.** Integrity is about changes, not about reading.
* **Anything below seL4’s abstract specification.** seL4’s refinement proofs connect that to the C code, and this session does not build them.

The kernel configuration is the one of `SEL4_KERNEL=verified` for the Raspberry Pi 4 (`AARCH64_bcm2711_verified.cmake`).

[The specification](../../docs/spec/proofs.md#sel4s-integrity-proofs) has the conditions for the import, and what has been reviewed.
