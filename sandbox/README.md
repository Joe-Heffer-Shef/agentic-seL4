# Secure sandbox

Code for strand 1: the system that contains AI agents and enforces their permissions at run time. The design is specified in [docs/spec/sandbox.md](../docs/spec/sandbox.md).

| Path | Contents | Status |
| --- | --- | --- |
| `model/agentic_model/` | Executable reference model of the capability monitor: the six operations, the derivation tree, taint, and the revocation clean-up protocol | Working |
| `model/tests/` | Unit tests for the model | Working |
| `monitor/include/agentic/monitor.h` | Control interface between the supervisor and the monitor | Draft |
| `monitor/src/monitor.c` | seL4 implementation of the monitor | `grant` and `revoke` for memory buffers |
| `monitor/src/boot.c` | Trusted start-up code: creates protection domains and loads their programs | Working on x86-64 |
| `harness/` | Test system that boots the monitor with a supervisor, clients and a file server, and checks what they can do | Working |
| `CMakeLists.txt`, `settings.cmake` | Build of the bootable image | Working |

## The seL4 monitor

```sh
make fetch           # once: download the pinned seL4 sources
make check-monitor   # build, boot in QEMU and check the output
```

This needs Docker, like the tutorials. The output is one `ok` or `not ok` line for each check, then a total. [Implementation status](../docs/spec/sandbox.md#implementation-status) lists what is covered and what is not.

`harness/main.c` is the system description: which domains and buffers exist, and what each domain starts with. `harness/supervisor.c` holds the checks. Everything under `monitor/` counts towards the trusted computing base (metric P3), so test code stays out of it.

## The reference model

The model is a specification written in Python (3.11 or later, standard library only). It exists so that the monitor’s behaviour can be pinned down and tested, and the scenario suite written, before the seL4 code exists. When the seL4 monitor is built, it has to pass the same scenarios.

```python
from agentic_model import Monitor, Obj

m = Monitor()
m.add_object(Obj("vault", "store", label=frozenset({"credentials"}), contents="secret"))
m.add_object(Obj("web", "tool", server="net", external=True))
web = m.mint("agent", "web", {"call"}, badge=1)
m.grant("agent", "vault", {"read"})   # taints the agent, which cuts off web
m.call("agent", web, "secret")        # raises Denied
```

Run the tests with `make test`, or on their own with `python3 -m unittest discover -s sandbox/model/tests`.

The operation names in `agentic_model.OPERATIONS` must match the `AGENTIC_OP_*` values in `monitor.h` and the `[[operation]]` tables in `project/plan.toml`. `make test` checks all three.

What the model leaves out is listed at the end of the specification.
