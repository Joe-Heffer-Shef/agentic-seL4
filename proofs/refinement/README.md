# Refinement to the C monitor

The start of `THM-11`: a proof that the monitor’s C code does what the abstract model says. It covers [`core.c`](../../sandbox/monitor/src/core.c), which makes every policy decision and contains no kernel calls.

`THM-11` stays `planned`. `make audit-proofs` and CI do not read these sessions, so nothing here counts as proved.

| Session | Contents |
| --- | --- |
| `Agentic_seL4_C_Core` | `Agentic_C_Plat.thy` describes the state behind [`platform.h`](../../sandbox/monitor/include/agentic/platform.h). `Agentic_C_Monitor.thy` reads `core.c` and abstracts it with [AutoCorres2](https://www.isa-afp.org/entries/AutoCorres2.html) |
| `Agentic_seL4_C_Base` (`base/`) | The abstracted code together with the model’s invariants, kept as a saved heap |
| `Agentic_seL4_Refinement` (`proof/`) | The state relation and the proofs about each C function |

The theories in `proof/` build on each other in this order:

| Theory | Contents |
| --- | --- |
| `Agentic_C_Pointers.thy` | Where each domain, object and capability sits inside the monitor |
| `Agentic_C_Encoding.thy` | How C words stand for rights, labels and kinds |
| `Agentic_C_Relation.thy` | The relation between the C state and the abstract state |
| `Agentic_C_Frames.thy` | What a write to one field leaves unchanged |
| `Agentic_C_Helpers.thy` | Specifications of the platform calls and of `core.c`’s helpers up to `issue` |
| `Agentic_C_Cleanup.thy` | What `unmap`, `leave_server`, `clean_up` and the functions they call do to the C state when every platform call succeeds. The match with `cleanup_one` in the abstract model is not proved |

`c-include/` has small versions of `stdint.h` and `stdbool.h`, because the C parser does not accept the GNU extensions in the system headers.

## Checking the proofs

```sh
mkdir -p workspace/.isabelle && chmod 0777 workspace/.isabelle
ISABELLE_CACHE_DIR=$PWD/workspace/.isabelle make check-refinement
```

This needs Docker. The first run downloads the AFP release pinned in [`proofs/docker/Dockerfile`](../docker/Dockerfile) and builds AutoCorres2, which takes about 20 minutes on eight cores. The cache directory keeps the result. The container’s user has a different ID from yours, so the directory must be writable by everyone.

Run this after every change to `core.c` or to the headers it includes. CI does not, so a change there can break these proofs without any check failing.

## What a finished proof would say

The proof assumes that each function in `platform.h` does what `Agentic_C_Plat.thy` says. Those functions make the kernel calls and talk to tool servers, so they need a separate argument based on the seL4 proofs. It also assumes the sizes of C types on AArch64 as `c-include/stdint.h` gives them, with `L4V_ARCH=ARM64`. AutoCorres2 assumes 32-bit ARM if that is not set, and a build for the wrong size stops at `target_is_64_bit`.

Work is tracked in issue #30 and its sub-issues.
