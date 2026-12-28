# Benchmarks

Performance measurements for metrics P1 (revocation latency) and P2 (IPC and end-to-end overhead against Firecracker and gVisor). Methods are defined in [metrics.md](../docs/project/metrics.md#performance).

There are no measurements yet. The programs that take them work in QEMU and wait for a [Raspberry Pi 4](../docs/proposals/performance-hardware.md), which has been ordered and has not arrived ([#56](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/56)). [`sandbox/README.md`](sandbox/README.md) says how to run them and what they time. What is here:

| Path | Contents |
| --- | --- |
| [`sandbox/configurations.toml`](sandbox/configurations.toml) | What to measure, with which parameters and how many runs |
| [`sandbox/run_sel4.py`](sandbox/run_sel4.py) | Runs the seL4 images in [`sandbox/sel4/`](sandbox/sel4/), on a board or as a dry run in QEMU |
| [`sandbox/run_containers.py`](sandbox/run_containers.py) | Measures tool calls between containers, with `runc` and gVisor |
| [`sandbox/run_microvm.py`](sandbox/run_microvm.py) | Measures tool calls between two Firecracker microVMs |
| [`sandbox/results.py`](sandbox/results.py) | Checks raw results against that list, and prints the median, the 99th percentile and the overhead against each baseline |
| `results/` | Raw results |

For each run:

* put the raw results in `results/`, named `YYYY-MM-DD-<what>.json`, in the format that `results.py` describes, then run `python3 benchmarks/sandbox/results.py`;
* record each headline figure as a `[[measurement]]` entry in [`project/plan.toml`](../project/plan.toml), pointing at the results file;
* note the hardware, seL4 configuration and commit for every run.

Timings from QEMU are not representative, so `results.py` rejects them.

## Proving benchmarks

* [`proving/dev_suite.toml`](proving/dev_suite.toml): frozen stratified obligations from `Agentic_Model` and `Agentic_Invariants` for evaluating the AI proof orchestrator ([`proofs/prover/`](../proofs/prover/)). Run with `python3 -m proofs.prover eval --suite benchmarks/proving/dev_suite.toml --mock`.
* [`proving/holdout_suite.toml`](proving/holdout_suite.toml): 24 held-out lemmas from l4v and the Archive of Formal Proofs for metric AI2, named but not quoted. [`proving/holdout.toml`](proving/holdout.toml) keeps them out of premise search. The [protocol](../docs/proposals/holdout-protocol.md) sets the rules for reporting.
