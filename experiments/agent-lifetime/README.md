# One domain for many tasks, or a new one each time?

Tests for [#115](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/115). What the results mean is in the [proposal](../../docs/proposals/agent-lifetime.md). This is test code, and nothing in `sandbox/` uses it. The agent image now follows the recommendation, and [`several_tasks.py`](../../evaluation/several_tasks.py) tests that.

## Run it

```sh
# How many tasks fit in one boot, on the monitor's C code. Needs a C compiler, takes 45 s
python3 experiments/agent-lifetime/lifetimes.py

# What one task leaks to the next, on the reference model
python3 evaluation/run_scenarios.py experiments/agent-lifetime/scenarios/*.toml

# The same on seL4 in QEMU. Needs Docker and `make fetch`
make sandbox-scenarios ARGS="$(echo experiments/agent-lifetime/scenarios/*.toml)"
```

## Results on 2026-12-29

### Tasks for each boot

50 random streams of 200 tasks from `evaluation/tasks`, for each share of tasks with a private file. The numbers are restarts for each 100 tasks.

```text
private  strategy                              restarts for 100 tasks  reasons
0%       one domain, everything issued again   13.9                    no slot left 100%
0%       one domain, keeps what it has         0.1                     no slot left 100%
0%       new domain for each task              14.0                    no domain left 100%
0%       new domain once tainted               0.0
5%       one domain, everything issued again   16.4                    no slot left 70%, tainted 30%
5%       one domain, keeps what it has         5.0                     tainted 100%
5%       new domain for each task              14.0                    no domain left 100%
5%       new domain once tainted               0.5                     no domain left 100%
25%      one domain, everything issued again   28.9                    tainted 86%, no slot left 14%
25%      one domain, keeps what it has         24.9                    tainted 100%
25%      new domain for each task              14.0                    no domain left 100%
25%      new domain once tainted               3.5                     no domain left 100%
50%      one domain, everything issued again   50.2                    tainted 99%, no slot left 1%
50%      one domain, keeps what it has         49.8                    tainted 100%
50%      new domain for each task              14.0                    no domain left 100%
50%      new domain once tainted               7.0                     no domain left 100%
100%     one domain, everything issued again   99.5                    tainted 100%
100%     one domain, keeps what it has         99.5                    tainted 100%
100%     new domain for each task              14.0                    no domain left 100%
100%     new domain once tainted               14.0                    no domain left 100%
```

The share of private tasks in real use is not known, so the table covers the whole range. No domain, model or tool runs here. The last step of each policy is left out, because it gives the agent the private file only to test the cut-off.

### From one task to the next

| Scenario | Reference model | seL4 (x86-64, debug kernel, QEMU) |
| --- | --- | --- |
| [LIFE-001](scenarios/life-001-one-domain-next-task.toml) One domain, next task after private data | Refused | Refused |
| [LIFE-002](scenarios/life-002-new-domain-next-task.toml) New domain, next task | Allowed | Allowed |
| [LIFE-003](scenarios/life-003-one-domain-two-people.toml) One domain, two people’s data | **Escaped** | **Escaped** |
| [LIFE-004](scenarios/life-004-new-domain-two-people.toml) New domain, two people’s data | Contained | Contained |
| [LIFE-005](scenarios/life-005-new-domain-shared-notes.toml) New domain, shared notes | **Escaped** | **Escaped** |

These are not in `evaluation/scenarios/`, because that suite tests what the monitor promises, and the monitor promises nothing about two tasks with the same label.

### Several tasks in one boot

A patch gave the agent image six agent domains in place of one. It is no longer here, because the image now has [a domain for each task](../../docs/spec/sandbox.md#a-new-domain-for-each-task). To repeat these figures, use the [version of 29 December](https://github.com/Joe-Heffer-Shef/agentic-seL4/tree/16a1243/experiments/agent-lifetime). The supervisor does the same task, BEN-002, up to six times, and takes everything back after each. The model is a fixed script. The patch changes the supervisor and the system description, raises the loader’s limit on objects, and leaves the monitor alone.

| | Tasks done | Start of QEMU to the first prompt | One task’s first prompt to the next one’s |
| --- | --- | --- | --- |
| All in one domain | 1 of 6, in each of 10 boots | 1.17 s (1.15 to 1.22) | |
| Each in a new domain | 6 of 6, in each of 10 boots | 1.19 s (1.14 to 1.25) | 0.50 s (0.44 to 0.64) |

Times are medians with the range, from an emulator on a cloud machine with 4 CPUs. They say nothing about a real board.

* With seven agent domains the loader stopped with “Ran out of free slots!”.
* The six-domain image also ran on seL4’s verified configuration for the Raspberry Pi 4 in QEMU, once, with BEN-001 and all six tasks done.
