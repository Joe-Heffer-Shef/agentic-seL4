# Sandbox benchmarks

How to measure revocation latency ([P1](../../docs/project/metrics.md#p1-revocation-latency)) and the overhead of a tool call (part of [P2](../../docs/project/metrics.md#p2-ipc-and-end-to-end-task-overhead)). [`configurations.toml`](configurations.toml) lists every case, and [`results.py`](results.py) checks results against it.

| Benchmark | On | Program | State |
| --- | --- | --- | --- |
| `revoke` (P1) | seL4 | [`run_sel4.py`](run_sel4.py) | Runs in QEMU. Not run on a board |
| `tool-call` (P2) | seL4 | [`run_sel4.py`](run_sel4.py) | As above |
| `tool-call` (P2) | `container`, `gvisor` | [`run_containers.py`](run_containers.py) | Runs on x86-64. Not run on a Raspberry Pi |
| `tool-call` (P2) | `microvm` | [`run_microvm.py`](run_microvm.py) | Runs on x86-64. Not run on a Raspberry Pi |
| `benign-task` (P2) | All | None | Needs an agent on each baseline, and the network on the board |

**There are no results yet.** They need the [Raspberry Pi 4](../../docs/proposals/performance-hardware.md). QEMU does not model time, so a run there shows only that the programs work.

## Dry run

```sh
SEL4_PLAT=bcm2711 make sandbox-bench
```

This builds two images and boots each in QEMU, which takes a few seconds once they are built. CI does the same. The files go to `workspace/bench/` with the backend `sel4-qemu`, which `results.py` refuses unless given `--dry-run`.

## On the board

1. Commit everything, then build with `SEL4_PLAT=bcm2711 make board-card`. The results name the commit that the image was built from, and `results.py` refuses one with other changes.
2. Prepare the card as in [the first boot](../../docs/raspberry-pi.md). In its `config.txt`, choose `kernel=revoke.img` or `kernel=tool-call.img`, and remove the `#` from the two lines that fix the clock speed.
3. Start the reader, then the board. The output is on the console (GPIO 14 and 15), at 115200 baud:

   ```sh
   benchmarks/sandbox/run_sel4.py revoke --serial /dev/ttyUSB0 \
       --hardware "Raspberry Pi 4B 1 GB, 1.5 GHz fixed"
   ```

   If a terminal program has saved the output in a file, use `--log FILE` in place of `--serial`.

4. Start Linux on the same board, at the same clock speed, for the baselines. gVisor needs [setting up](../../evaluation/baselines/README.md#boundary-probes) first. Use the same text for `--hardware`, since `results.py` compares only runs where it is equal:

   ```sh
   for core in "" "--core 0"; do
       benchmarks/sandbox/run_containers.py container gvisor $core \
           --hardware "Raspberry Pi 4B 1 GB, 1.5 GHz fixed" --output benchmarks/results
   done
   ```

5. Run the [Firecracker test](#firecracker) on the same Linux, with the same text for `--hardware`.
6. Run `python3 benchmarks/sandbox/results.py`, commit the files, and add a `[[measurement]]` for each headline figure.

The images print on the console because the board has the pins of only one serial port on its header at a time, and seL4’s boot loader stops if that is not the console.

## Memory

The board has 1 GB, of which its graphics processor keeps 76 MB. Everything that is written so far should fit:

| Test | Memory | How this is known |
| --- | --- | --- |
| Either seL4 image, with 1000 grants | 36 MB | Pages used in QEMU, with a kernel built for 1 GB, before each program’s heap was cut from 1 MB to 64 KB. None is above the board’s memory |
| Docker with the two containers | About 180 MB | Fall in free memory on an x86-64 machine |
| Docker with gVisor | About 210 MB | The same |
| Two microVMs | At most 266 MB | 128 MiB each, and the 5 MiB that Firecracker [allows itself](https://github.com/firecracker-microvm/firecracker/blob/main/SPECIFICATION.md) for each |

That leaves Linux at least 680 MB. None of the baselines has been run on a machine with 1 GB.

* Use Ubuntu Server without a desktop, and compile nothing large on the board.
* Stop Docker before the Firecracker test (`sudo systemctl stop docker docker.socket containerd`), and run one test at a time.
* Switch swap off (`sudo swapoff -a`). A test that does not fit then fails, and is not just slow.

## Firecracker

[`run_microvm.py`](run_microvm.py) needs Linux with `/dev/kvm` that you can open, user namespaces that do not need root, and a C compiler. It does not use root or change the host’s network.

1. Download a [release of Firecracker](https://github.com/firecracker-microvm/firecracker/releases) for the machine’s processor, and check it against the SHA-256 file beside it.
2. Download a guest kernel. Firecracker’s own tests use the ones in a public store, for `aarch64` and `x86_64`:

   ```sh
   curl -fLO https://s3.amazonaws.com/spec.ccfc.min/firecracker-ci/20260325-b5ac3a6ee7bc-0/$(uname -m)/vmlinux-6.1.164
   ```

3. Run it on any core, and then on one:

   ```sh
   for core in "" "--core 0"; do
       benchmarks/sandbox/run_microvm.py --firecracker FILE --kernel FILE $core \
           --hardware "Raspberry Pi 4B 1 GB, 1.5 GHz fixed" --output benchmarks/results
   done
   ```

The client and the tool have a microVM each, with one processor, 128 MiB, and nothing but the kernel and the program. Firecracker’s system call filter is on. Its jailer needs root and is not used. It confines the Firecracker process on the host, and a call does not go through it.

A machine that is itself virtual, such as WSL or a cloud server, adds its own cost to each exit from a microVM. A run there is a dry run only.

## What is timed

### `revoke`

A driver takes the supervisor’s place. It reads the cycle counter, asks the monitor to revoke, and reads the counter again when the reply comes.

* **Other grants.** Four other clients hold 0, 10, 100 or 1000 grants of the same tool between them, with `call` and `write` on each. After each set of runs, every one of these grants is used, to show that it survived.
* **Without shared state**, one request revokes the client’s `call` and `write` on the tool.
* **With shared state**, the client also has a 4 KiB buffer that it has filled, and the tool holds eight messages from it. Two requests are timed together: one for the tool, which drops the messages, and one for the buffer, which wipes it. This is what it takes to remove everything that the client has. The [definition of P1](../../docs/project/metrics.md#p1-revocation-latency) does not say how many requests to count.
* **No call is in flight.** Revoking one would also delete the reply capability that the server saved.
* **Clean-up is checked** after every run: the tool counts the messages it still has and the words in the buffer that are not zero. Before the runs that count, it is also checked that there was something to clear.

### `tool-call`

The client times a call to a tool that returns at once. With 4096 bytes, it first writes them to the shared buffer, and the tool reads them all. On the baselines, the same exchange uses one open TCP connection between two containers on a private network, with the [hardening](../../evaluation/baselines/README.md#configuration) of the boundary probes, or between two microVMs on a bridge.

Each benchmark has 100 runs to warm up, and then 1000 that count. Cases alternate where they can, so that a slow change affects all of them.

## What to know when reading results

* **The kernel** has the settings of `AARCH64_bcm2711_verified.cmake` with two differences, which let programs read the cycle counter and the timer. Its memory is set to 1 GB, as in the [other images](../../docs/running-sel4.md#on-the-verified-configuration). It is therefore not the verified kernel, and neither counter may be switched on in a deployment.
* **The monitor for `revoke` has higher limits**, which 1000 grants need. The build copies the normal sources and replaces five constants (`raise_limit` in [`CMakeLists.txt`](../../sandbox/system/CMakeLists.txt)). The monitor’s sources do not change, and each result records the values. `tool-call` uses the normal limits, because the tool runtime searches its whole table of clients on every call.
* **The state is reset between runs.** The monitor never reuses a badge or a slot number, and its loops run over every slot that a domain has had. Without a reset, each run would be slower than the one before. [`forget.c`](sel4/forget.c) answers one more request that forgets a client’s revoked grants. This adds one comparison to every request that is timed.
* **Timer interrupts are left in.** seL4 has one every 2 ms, so some samples include one.
* **The cycle counter is checked.** The kernel runs at EL2, where the counter stands still unless it is told otherwise, and a revocation would then look almost free. The image compares the counter with the timer in user mode and in the kernel, and `run_sel4.py` refuses the run if they differ by more than 2%.
* **The two designs differ.** seL4 passes data in shared memory and the baselines use TCP. This is how each would normally be built, so the comparison is of designs, and not of kernels alone.
