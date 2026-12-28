# An experiment with capDL

A small seL4 system that the project’s pinned [capDL loader](https://github.com/seL4/capdl) starts from a specification. It tests whether the loader can start the sandbox, and supports [question 1 of the kernel design proposals](../../docs/proposals/kernel-design.md#1-boot-method). It is test code, and nothing in `sandbox/` uses it. Since then the sandbox image itself [starts this way](../../docs/spec/sandbox.md#starting-from-a-capdl-specification).

[capDL](https://docs.sel4.systems/projects/capdl/) describes every object and capability that a system starts with. The loader creates them, starts the threads and suspends itself. `spec.py` writes the specification for a monitor and one client, with 13 more domains that never start, so that it has as many as the sandbox image. `src/monitor.c` then makes the kernel calls that the real monitor makes.

## Run it

This needs Docker and the pinned sources ([set-up](../../docs/running-sel4.md)):

```sh
make fetch
experiments/capdl/run.sh                   # three kernels, in parallel
experiments/capdl/run.sh bcm2711-verified  # one of them
```

The kernels are those of the sandbox image: `pc99` and `bcm2711` print and have debug calls, and `bcm2711-verified` has [seL4’s verified configuration](../../docs/running-sel4.md#on-the-verified-configuration). The first run also builds the capDL tool, which takes about half a minute. The specification is in `workspace/capdl-<kernel>_build/experiment.cdl`, and the output in `workspace/capdl-<kernel>.log`.

## Results

On 2026-12-27 all three kernels gave the results in `check_texts.py`, in QEMU. A value of 1 means yes and 0 means no, unless the line says that it counts something.

| Lines | Tests |
| --- | --- |
| `S1` | Whether another domain runs before the monitor |
| `S2`, `S3` | How many capabilities the monitor and the client hold, which is what the specification gives them |
| `E1` to `E6` | Badges: one from the specification, and one that the monitor gives out and revokes later |
| `F1` to `F5` | A buffer that the specification leaves unmapped, which the monitor maps and unmaps |
| `T1` | Whether the monitor can suspend a domain |

What the experiment does not show in its output:

* **The loader’s space is limited.** It keeps all capabilities in the root CNode, which has 2<sup>12</sup> slots in the verified configuration, and uses two for each page: the object, and the copy that is mapped. Every program linked with `libsel4muslcsys` has a heap of 1 MB by default, or 256 pages. With that heap the 15 domains have 4,309 pages there, and the system did not start on the verified kernel, even with room for 8,192 objects (see below). With the sandbox’s heap of 64 KB they have 709, and it does.
* **On the verified kernel the loader fails without a message.** A specification that is too large and one that is wrong look the same, because nothing prints. The debug kernel gives the reason.
* **`CapDLLoaderMaxObjects` has to fit.** The loader wants that many free slots, whatever the specification needs, and the default, 4096, is more than the root CNode has. It also has to be more than the number of objects, which is up to 1,026 here. A debug build stops with an assertion in both cases, and a verified one does not check.
* **A capability to another domain’s CNode needs no guard**, or the monitor would have to name the slots by their full 64-bit address. The library sets a guard only for capabilities that it is told about (`update_guard_size_caps`).
