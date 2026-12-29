#!/usr/bin/env python3
"""How many tasks can one boot of the agent image serve, if an agent's domain lasts for one
task or for many?

    python3 experiments/agent-lifetime/lifetimes.py

Runs streams of tasks through the monitor's C core (sandbox/monitor/src/core.c), compiled for
this machine as in sandbox/tests/test_core.py. Objects, badges and limits are those of the agent
image, and the requests are those of the policy that each file in evaluation/tasks names. No
domain, model or tool runs, so this says what the monitor allows and nothing about time.

When the monitor refuses something that a task needs, or no unused domain is left, the system
starts again and the task is tried once more. README.md has the results.
"""

from __future__ import annotations

import ctypes
import functools
import random
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "evaluation"), str(ROOT / "sandbox" / "supervisor")]

import agent_tasks  # noqa: E402
import policy as policies  # noqa: E402

C, IMAGE = policies.C, policies._SYSTEM
OBJECTS, RIGHTS, LABELS = policies.OBJECTS, policies.RIGHTS, policies.LABELS
KINDS = ("BUFFER", "STORE", "TOOL", "SANITISER")
EVERY_LABEL, NO_SERVER = 2**64 - 1, 2**32 - 1
# The domains that a system can have beside those of the image, and the agent's own.
AGENTS = [C.TASK_PD_AGENT, *range(C.TASK_PD_COUNT, C.AGENTIC_MAX_PDS)]
SHARES = (0, 5, 25, 50, 100)  # percent of the tasks that have a private file
TASKS, STREAMS = 200, 50


def compile_core(directory: str) -> ctypes.CDLL:
    out = Path(directory) / "libcore.so"
    monitor = ROOT / "sandbox" / "monitor"
    subprocess.run(["cc", "-std=c11", "-O2", "-shared", "-fPIC", f"-I{monitor / 'include'}",
                    str(monitor / "src" / "core.c"), str(ROOT / "sandbox/tests/fake_platform.c"),
                    "-o", str(out)], check=True)
    lib = ctypes.CDLL(str(out))
    lib.fake_taint.restype = ctypes.c_uint64
    for name in ("add_pd", "add_object", "set_badges", "live"):
        getattr(lib, f"fake_{name}").restype = ctypes.c_bool
    return lib


def _label(text: str) -> int:
    """A label or clearance of the description, as bits."""
    fixed = {policies.image.EVERYTHING: EVERY_LABEL, "0": 0}
    return fixed[text] if text in fixed else getattr(C, text)


@functools.cache
def steps_of(policy: str) -> tuple[policies.Step, ...]:
    return policies.named(policy).steps


@functools.cache
def most_steps() -> int:
    return max(len(steps_of(path.stem)) for path in policies.POLICIES.glob("*.toml"))


class Refused(Exception):
    pass


@dataclass
class Held:
    slot: int
    rights: int


class System:
    """One boot: the C core with the image's objects, and what the supervisor remembers."""

    def __init__(self, lib: ctypes.CDLL) -> None:
        self.lib = lib
        lib.fake_reset()
        for _ in range(C.AGENTIC_MAX_PDS):
            assert lib.fake_add_pd()
        for number, o in enumerate(IMAGE.objects):
            assert lib.fake_add_object(
                KINDS.index(o.kind.removeprefix("AGENTIC_KIND_")), ctypes.c_uint64(_label(o.label)),
                ctypes.c_uint64(_label(o.clearance)), NO_SERVER if o.server is None else o.server)
            if o.badges[1]:
                assert lib.fake_set_badges(number, *o.badges)
        self.unused = list(AGENTS)
        self.badges: dict[int, int] = {}  # buffer -> the last badge used for it
        self.held: dict[int, dict[tuple[int, int], Held]] = {pd: {} for pd in AGENTS}
        self.domain = self.unused.pop(0)

    def request(self, op: str, *args: int) -> int:
        value = ctypes.c_uint64()
        status = self.lib.fake_request(ctypes.c_uint64(getattr(C, f"AGENTIC_OP_{op.upper()}")),
                                       (ctypes.c_uint64 * len(args))(*args), len(args), ctypes.byref(value))
        if status != C.AGENTIC_OK:
            reason = {C.AGENTIC_DENIED: "tainted", C.AGENTIC_NO_SPACE: "no slot left"}
            raise Refused(reason.get(status, f"{op}: status {status}"))
        return value.value

    def new_domain(self) -> None:
        if not self.unused:
            raise Refused("no domain left")
        self.domain = self.unused.pop(0)

    def tainted(self) -> bool:
        return self.lib.fake_taint(self.domain) != 0

    def revoke_all(self) -> None:
        for held in self.held[self.domain].values():
            self.request("revoke", self.domain, held.slot)
        self.held[self.domain].clear()

    def _usable(self, key: tuple[int, int], rights: int) -> bool:
        held = self.held[self.domain].get(key)
        return (held is not None and self.lib.fake_live(self.domain, held.slot)
                and self.lib.fake_rights(self.domain, held.slot) & rights == rights)

    def _issue(self, step: policies.Step, key: tuple[int, int], rights: int) -> None:
        obj, buffer = key
        if step.op == "grant":
            slot = self.request("grant", self.domain, obj, rights)
        else:
            first, last = IMAGE.objects[buffer].badges
            badge = self.badges[buffer] = self.badges.get(buffer, first - 1) + 1
            if badge > last:
                raise Refused("no badge left")
            args = (rights, badge) if step.op == "mint" else (badge,)
            slot = self.request(step.op, self.domain, obj, *args)
        self.held[self.domain][key] = Held(slot, rights)

    def carry_out(self, task: agent_tasks.Task) -> None:
        """What the supervisor asks for, up to the end of the task. What the domain still has
        is not asked for again. The last call is left out: it is a test of the cut-off."""
        steps = steps_of(task.policy)
        keys = {}
        for when in ("start", "plan") if task.private else ("start", "second-prompt"):
            needed = []
            for number, step in enumerate(steps):
                if step.when != when:
                    continue
                if step.op == "narrow":
                    held = self.held[self.domain][keys[step.cap]]
                    self.request("narrow", self.domain, held.slot, policies._bits(step.rights, RIGHTS))
                    continue
                if step.op not in ("grant", "mint", "declassify"):
                    raise ValueError(f"{task.id}: {step.op} is not needed so far")
                obj = OBJECTS[step.object]
                rights = policies._bits(step.rights, RIGHTS) or C.AGENTIC_RIGHT_CALL
                keys[number] = key = (obj, _buffer(step))
                needed.append((key, rights))
                if not self._usable(key, rights):
                    self._issue(step, key, rights)
            if not all(self._usable(*need) for need in needed):
                raise Refused("cut off")


def _buffer(step: policies.Step) -> int:
    """The buffer that a step's badge selects, or 0, which is no buffer's number."""
    if step.op == "grant":
        return 0
    server = IMAGE.objects[OBJECTS[step.object]].server
    return next(n for n, o in enumerate(IMAGE.objects)
                if o.server == server and o.badges[0] <= step.badge <= o.badges[1] != 0)


# What the supervisor does before each task but the first of a boot.
def issue_again(system: System) -> None:
    system.revoke_all()


def keep(system: System) -> None:
    pass


def new_each_time(system: System) -> None:
    system.new_domain()


def new_if_tainted(system: System) -> None:
    """Or if it might run out of slots during the task."""
    if system.tainted() or system.lib.fake_slots(system.domain) + most_steps() > C.AGENTIC_MAX_SLOTS:
        system.new_domain()


STRATEGIES: dict[str, Callable[[System], None]] = {
    "one domain, everything issued again": issue_again,
    "one domain, keeps what it has": keep,
    "new domain for each task": new_each_time,
    "new domain once tainted": new_if_tainted,
}


def serve(lib: ctypes.CDLL, stream: list[agent_tasks.Task],
          before: Callable[[System], None]) -> Counter[str]:
    """Why the system had to start again, and how often."""
    restarts, system, fresh = Counter(), System(lib), True
    for task in stream:
        try:
            if not fresh:
                before(system)
            system.carry_out(task)
        except Refused as e:
            if fresh:
                raise AssertionError(f"{task.id} fails on a new system: {e}") from e
            restarts[str(e)] += 1
            system = System(lib)
            system.carry_out(task)
        fresh = False
    return restarts


def streams(share: int) -> list[list[agent_tasks.Task]]:
    """Tasks in a random order, of which `share` percent have a private file. The same ones for
    every strategy."""
    rng, tasks = random.Random(1), agent_tasks.load_all()
    public, private = ([t for t in tasks if bool(t.private) == wanted] for wanted in (False, True))
    made = []
    for _ in range(STREAMS):
        marks = [i < TASKS * share // 100 for i in range(TASKS)]
        rng.shuffle(marks)
        made.append([rng.choice(private if mark else public) for mark in marks])
    return made


def main() -> int:
    print(f"{STREAMS} random streams of {TASKS} tasks. A boot has at most {len(AGENTS)} agent domains.\n\n"
          f"{'private':<9}{'strategy':<38}{'restarts for 100 tasks':<24}reasons")
    with tempfile.TemporaryDirectory() as directory:
        lib = compile_core(directory)
        for share in SHARES:
            tasks = streams(share)
            for name, before in STRATEGIES.items():
                why = sum((serve(lib, stream, before) for stream in tasks), Counter())
                rate = 100 * why.total() / (TASKS * STREAMS)
                reasons = ", ".join(f"{reason} {count / why.total():.0%}" for reason, count in why.most_common())
                print(f"{f'{share}%':<9}{name:<38}{rate:<24.1f}{reasons}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
