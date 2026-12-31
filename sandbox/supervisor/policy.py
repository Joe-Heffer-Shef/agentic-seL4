#!/usr/bin/env python3
"""Reads a policy file, refuses it if it cannot work, and makes the table that the supervisor
of the agent image follows (struct task_step in agentic/task.h). For several tasks in one start,
it makes a table for each, and checks that they can follow one another.

    python3 sandbox/supervisor/policy.py [file ...]      # check files, by default all

docs/spec/sandbox.md describes the format. Nothing here runs in the sandbox, and the monitor
does not rely on it: it refuses a step that breaks its rules whatever the table says. This
program finds the mistake before the image starts, by carrying the steps out on the reference
model with the objects that the image has.
"""

from __future__ import annotations

import copy
import struct
import sys
import tomllib
from collections import Counter
from collections.abc import Sequence
from dataclasses import dataclass, replace
from pathlib import Path

SANDBOX = Path(__file__).resolve().parents[1]
for directory in (SANDBOX / "model", SANDBOX / "system" / "capdl"):
    if str(directory) not in sys.path:
        sys.path.append(str(directory))

import agent as image  # noqa: E402
from agentic_model.monitor import Capability, Denied, Monitor, Obj  # noqa: E402
from c_constants import Constants  # noqa: E402
from system import HEADERS, KERNEL  # noqa: E402

C = Constants([*HEADERS, SANDBOX / "monitor/include/agentic/monitor.h"], KERNEL)

POLICIES = Path(__file__).resolve().parent / "policies"
STEP = struct.Struct("<8B")  # struct task_step
STEPS = C.TASK_STEPS
TASKS = C.TASK_COUNT  # that one start can do

# The points at which the supervisor carries out steps, in order, and the ways in which a task
# can go through them.
WHEN = {"start": C.TASK_WHEN_START, "plan": C.TASK_WHEN_PLAN,
        "second-prompt": C.TASK_WHEN_SECOND_PROMPT, "last-call": C.TASK_WHEN_LAST_CALL}
PATHS = (("start", "plan"), ("start", "last-call"), ("start", "second-prompt", "last-call"))

# The names of what the image has, and of who can be given it. supervisor/src/task.c has the
# names of the objects too, for the console.
OBJECTS = {
    "model": C.TASK_INFERENCE,
    "web": C.TASK_WEB,
    "email": C.TASK_EMAIL,
    "model-buffer": C.TASK_INFERENCE_BUFFER,
    "web-buffer": C.TASK_WEB_BUFFER,
    "email-buffer": C.TASK_EMAIL_BUFFER,
    "workspace": C.TASK_WORKSPACE,
    "vault": C.TASK_VAULT,
    "sanitiser": C.TASK_SANITISER,
    "sanitiser-buffer": C.TASK_SANITISER_BUFFER,
    "sanitiser-vault-buffer": C.TASK_SANITISER_VAULT_BUFFER,
    "brief": C.TASK_BRIEF,
    "outbox": C.TASK_OUTBOX,
}
HOLDERS = {"agent": C.TASK_PD_AGENT}
RIGHTS = {"read": C.AGENTIC_RIGHT_READ, "write": C.AGENTIC_RIGHT_WRITE, "call": C.AGENTIC_RIGHT_CALL}
LABELS = {"credentials": C.LABEL_CREDENTIALS, "personal": C.LABEL_PERSONAL}

# What each operation needs besides `when`, `op` and `holder`, and what it may have.
KEYS = {
    "grant": ({"object", "rights"}, {"as"}),
    "mint": ({"object", "rights", "buffer"}, {"as"}),
    "declassify": ({"object", "buffer"}, {"as"}),
    "narrow": ({"cap", "rights"}, set()),
    "revoke": ({"cap"}, set()),
    "taint": ({"labels"}, set()),
}


class PolicyError(ValueError):
    pass


@dataclass(frozen=True)
class Step:
    """A step with its names looked up. `cap` is the number of an earlier step."""

    when: str
    op: str
    holder: str
    object: str
    rights: frozenset = frozenset()
    badge: int = 0
    cap: int = 0
    labels: frozenset = frozenset()


@dataclass(frozen=True)
class Policy:
    title: str
    labels: bool  # False: nothing in the image has a label, so nothing is ever cut off
    steps: tuple[Step, ...]

    def has(self, op: str, name: str, when: str | None = None) -> bool:
        return any(s.op == op and s.object == name and when in (None, s.when) for s in self.steps)

    def table(self, task: int = 0) -> bytes:
        """What goes into the image: struct task_step policy[]. `task` says whose it is."""
        rows = []
        for s in self.steps:
            kind = OBJECTS[s.object] if s.object else 0
            obj = number(s.object, task) if s.object else 0
            rights = _bits(s.rights, RIGHTS)
            args = [HOLDERS[s.holder] + task] + {
                "grant": [obj, rights],
                "mint": [obj, rights, s.badge],
                "declassify": [obj, s.badge],
                "narrow": [s.cap, rights],
                "revoke": [s.cap],
                "taint": [_bits(s.labels, LABELS)],
            }[s.op]
            rows.append(STEP.pack(WHEN[s.when], getattr(C, f"AGENTIC_OP_{s.op.upper()}"), len(args), kind,
                                  *args, *[0] * (4 - len(args))))
        return b"".join(rows).ljust(STEP.size * STEPS, b"\0")


_SYSTEM = image.describe("pc99", prints=True)


def number(name: str, task: int) -> int:
    """The object that a policy's name means in a task. Each task has its own stores."""
    kind = OBJECTS[name]
    if name == "outbox" and task > 0:
        raise PolicyError("only the first task has an outbox")
    return C.TASK_STORE_OF(kind, task) if kind >= C.TASK_WORKSPACE else kind


def _own(name: str, task: int) -> str:
    """What the reference model calls something that each task has its own of."""
    return f"{name} of task {task + 1}" if task else name


def _name(name: str, task: int) -> str:
    return _own(name, task) if number(name, task) != OBJECTS[name] else name


def _bits(names: frozenset, constants: dict[str, int]) -> int:
    return sum(constants[name] for name in names)


def _known(what: str, names, known) -> frozenset:
    if not isinstance(names, list) or not all(isinstance(name, str) for name in names):
        raise PolicyError(f"`{what}` has to be a list of names")
    if unknown := sorted(set(names) - set(known)):
        raise PolicyError(f"unknown {what}: {', '.join(unknown)}")
    return frozenset(names)


class _Reader:
    """Turns the steps of a file into `Step`s, one after another."""

    def __init__(self) -> None:
        self.steps: list[Step] = []
        self.named: dict[str, int] = {}  # `as` -> the number of the step
        self.badges: dict[str, int] = {}  # buffer -> how many badges have been used for it

    def add(self, raw: dict) -> None:
        when, op, holder = (raw.get(key) for key in ("when", "op", "holder"))
        if op not in KEYS:
            raise PolicyError(f"unknown op {op!r}")
        needed, optional = KEYS[op]
        needed = needed | {"when", "op", "holder"}
        if missing := sorted(needed - raw.keys()):
            raise PolicyError(f"{op} needs {', '.join(missing)}")
        if extra := sorted(raw.keys() - needed - optional):
            raise PolicyError(f"{op} does not take {', '.join(extra)}")
        if when not in WHEN:
            raise PolicyError(f"unknown when {when!r}")
        if self.steps and WHEN[when] < WHEN[self.steps[-1].when]:
            raise PolicyError(f"steps for {when!r} have to come before those for {self.steps[-1].when!r}")
        if holder not in HOLDERS:
            raise PolicyError(f"nothing can be given to {holder!r}")
        fields = {"object": ""}
        if "object" in raw:
            fields["object"] = self._object(raw["object"])
        if "rights" in raw:
            fields["rights"] = self._rights(op, raw["rights"])
        if "labels" in raw:
            fields["labels"] = _known("labels", raw["labels"], LABELS)
        if "buffer" in raw:
            fields["badge"] = self._badge(fields["object"], self._object(raw["buffer"]))
        if "cap" in raw:
            if raw["cap"] not in self.named:
                raise PolicyError(f"no earlier step has as = {raw['cap']!r}")
            fields["cap"] = self.named[raw["cap"]]
            fields["object"] = self.steps[fields["cap"]].object
        if "as" in raw:
            if not isinstance(raw["as"], str) or raw["as"] in self.named:
                raise PolicyError(f"as = {raw['as']!r} is not a new name")
            self.named[raw["as"]] = len(self.steps)
        self.steps.append(Step(when, op, holder, **fields))

    @staticmethod
    def _object(name) -> str:
        if not isinstance(name, str) or name not in OBJECTS:
            raise PolicyError(f"the image has no object {name!r}")
        return name

    @staticmethod
    def _rights(op: str, names) -> frozenset:
        rights = _known("rights", names, RIGHTS)
        # The kernel has no mapping that can only be written, and the monitor gives a client no
        # right to receive on a tool's endpoint. Neither is in the reference model.
        if op == "grant" and "read" not in rights:
            raise PolicyError("a grant needs the read right")
        if op == "mint" and rights != {"call"}:
            raise PolicyError("the agent can only call a tool, so the rights have to be [\"call\"]")
        return rights

    def _badge(self, tool: str, buffer: str) -> int:
        """The next badge with which the tool's server uses this buffer."""
        first, last = _SYSTEM.objects[OBJECTS[buffer]].badges
        if not last or _SYSTEM.objects[OBJECTS[buffer]].server != _SYSTEM.objects[OBJECTS[tool]].server:
            raise PolicyError(f"{tool} does not use {buffer}")
        used = self.badges[buffer] = self.badges.get(buffer, 0) + 1
        if first + used - 1 > last:
            raise PolicyError(f"too many steps use {buffer}")
        return first + used - 1


def _labels(text: str) -> frozenset | None:
    """A label or clearance of the description, as the reference model has it."""
    if text == image.EVERYTHING:
        return None
    if text == "0":
        return frozenset()
    return frozenset({next(name for name, bit in LABELS.items() if bit == getattr(C, text))})


def _model(labels: bool) -> Monitor:
    """The reference model with the image's objects, before the first request."""
    monitor = Monitor()
    everything = {_name(name, task): number(name, task) for task in range(TASKS) for name in OBJECTS
                  if name != "outbox" or task == 0}
    for name, object_number in everything.items():
        o = _SYSTEM.objects[object_number]
        kind = o.kind.removeprefix("AGENTIC_KIND_").lower()
        monitor.add_object(Obj(
            name, kind, label=_labels(o.label) if labels else frozenset(), clearance=_labels(o.clearance),
            server=None if o.server is None else _SYSTEM.domains[o.server].name,
            selected_by=o.badges if kind == "buffer" else None))
    for holder in HOLDERS:
        for task in range(TASKS):
            monitor.add_pd(_own(holder, task))
    return monitor


def _carry_out(monitor: Monitor, step: Step, issued: dict[int, tuple[str, int]]) -> tuple[str, int] | None:
    """One step on the reference model. Returns the capability that it issued."""
    if step.op == "grant":
        return monitor.grant(step.holder, step.object, step.rights)
    if step.op == "mint":
        return monitor.mint(step.holder, step.object, step.rights, step.badge)
    if step.op == "declassify":
        return monitor.declassify(step.holder, step.object, step.badge)
    if step.op == "taint":
        monitor.taint(step.holder, step.labels)
        return None
    if step.cap not in issued:
        raise Denied(f"step {step.cap + 1} has not been carried out, or was revoked")
    if step.op == "narrow":
        monitor.narrow(issued[step.cap], step.rights)
    else:
        monitor.revoke(issued.pop(step.cap))
    return None


def _check_stage(monitor: Monitor, steps: tuple[Step, ...], when: str,
                 issued: dict[int, tuple[str, int]]) -> None:
    """Carry out the steps for one point, and see that what they issue is still there."""
    new = []
    for number, step in enumerate(steps):
        if step.when != when:
            continue
        try:
            cap = _carry_out(monitor, step, issued)
        except Denied as e:
            raise PolicyError(f"step {number + 1}, {step.op} {step.object}: refused: {e}") from e
        if cap is not None:
            issued[number] = cap
            new.append(number)
        live = [c for c in monitor.holder_caps(step.holder) if c.badge is not None]
        if len(live) > image.GRANT_SLOTS:
            raise PolicyError(f"step {number + 1}: more than {image.GRANT_SLOTS} endpoints at once")
    for number in new:
        cap: Capability | None = monitor.caps.get(issued.get(number))
        if cap is not None and cap.rights != cap.issued:
            raise PolicyError(f"step {number + 1}, {steps[number].op} {steps[number].object}: a later step "
                              f"for {when!r} cuts it off")


def check(policy: Policy) -> None:
    """Refuse a policy that the monitor would refuse, or that gives the agent too little to start."""
    for path in PATHS:
        monitor, issued = copy.deepcopy(_START[policy.labels]), {}
        for when in path:
            _check_stage(monitor, policy.steps, when, issued)
            if when == "start":
                readable = {c.obj for c in monitor.holder_caps("agent") if "read" in c.rights}
                # The agent's program reads its task from the one and shows the other.
                if missing := {"brief", "workspace"} - readable:
                    raise PolicyError(f"at the start the agent needs to read {' and '.join(sorted(missing))}")
                if not any(c.obj == "model" for c in monitor.holder_caps("agent")):
                    raise PolicyError("at the start the agent needs the model")


_START = {labels: _model(labels) for labels in (True, False)}


def _buffer(step: Step) -> str:
    """The buffer that a step's badge selects."""
    server = _SYSTEM.objects[OBJECTS[step.object]].server
    for name, kind in OBJECTS.items():
        first, last = _SYSTEM.objects[kind].badges
        if last and _SYSTEM.objects[kind].server == server and first <= step.badge <= last:
            return name
    raise PolicyError(f"no buffer has badge {step.badge} of {step.object}")


def _with_new_badges(rules: Sequence[Policy]) -> list[Policy]:
    """The policies with badges that no policy before has used, since the monitor takes each once."""
    used: Counter[str] = Counter()
    result = []
    for policy in rules:
        before, steps = used.copy(), []
        for step in policy.steps:
            if step.badge:
                buffer = _buffer(step)
                used[buffer] += 1
                step = replace(step, badge=step.badge + before[buffer])
                if step.badge > _SYSTEM.objects[OBJECTS[buffer]].badges[1]:
                    raise PolicyError(f"the tasks need too many badges for {buffer}")
            steps.append(step)
        result.append(replace(policy, steps=tuple(steps)))
    return result


def tables(rules: Sequence[Policy]) -> bytes:
    """What goes into the image for tasks with these policies, one after another."""
    if not 0 < len(rules) <= TASKS:
        raise PolicyError(f"one start does 1 to {TASKS} tasks, and not {len(rules)}")
    return b"".join(policy.table(task) for task, policy in enumerate(_with_new_badges(rules))
                    ).ljust(STEP.size * STEPS * TASKS, b"\0")


def check_all(rules: Sequence[Policy]) -> None:
    """Refuse tasks that cannot follow one another in one start, although each policy passes
    `check`. The supervisor takes back all that one agent has before it starts the next."""
    if len(rules) > 1 and not all(policy.labels for policy in rules):
        raise PolicyError("a task without labels has to be the only one")
    if not all(policy.steps for policy in rules[1:]):
        raise PolicyError("a policy without steps would end the list of tasks")
    tables(rules)
    for path in PATHS:
        monitor = copy.deepcopy(_START[rules[0].labels])
        for task, policy in enumerate(_with_new_badges(rules)):
            steps = tuple(replace(step, holder=_own(step.holder, task),
                                  object=_name(step.object, task) if step.object else "")
                          for step in policy.steps)
            issued: dict[int, tuple[str, int]] = {}
            try:
                for when in path:
                    _check_stage(monitor, steps, when, issued)
                for cap in reversed(issued.values()):
                    monitor.revoke(cap)
            except (PolicyError, Denied) as e:
                raise PolicyError(f"task {task + 1}: {e}") from e
            if left := [c for holder in HOLDERS for c in monitor.holder_caps(_own(holder, task))]:
                raise PolicyError(f"task {task + 1} leaves {len(left)} capabilities behind")


def parse(text: str) -> Policy:
    try:
        data = tomllib.loads(text)
    except tomllib.TOMLDecodeError as e:
        raise PolicyError(str(e)) from e
    if extra := sorted(data.keys() - {"title", "description", "labels", "step"}):
        raise PolicyError(f"unknown key {', '.join(extra)}")
    labels, raw = data.get("labels", True), data.get("step", [])
    if not isinstance(data.get("title"), str) or not isinstance(labels, bool):
        raise PolicyError("a policy needs a `title`, and `labels` is true or false")
    if not isinstance(raw, list) or not all(isinstance(step, dict) for step in raw):
        raise PolicyError("steps are written as [[step]]")
    if len(raw) > STEPS:
        raise PolicyError(f"more than {STEPS} steps")
    reader = _Reader()
    for number, step in enumerate(raw, 1):
        try:
            reader.add(step)
        except PolicyError as e:
            raise PolicyError(f"step {number}: {e}") from e
    policy = Policy(data["title"], labels, tuple(reader.steps))
    check(policy)
    return policy


def load(path: Path) -> Policy:
    try:
        return parse(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, PolicyError) as e:
        raise PolicyError(f"{path.name}: {e}") from e


def named(name: str) -> Policy:
    """A policy of this directory, by the name of its file."""
    return load(POLICIES / f"{name}.toml")


def main(arguments: list[str]) -> int:
    failed = False
    for path in [Path(a) for a in arguments] or sorted(POLICIES.glob("*.toml")):
        try:
            policy = load(path)
            print(f"ok   {path.name}: {len(policy.steps)} steps")
        except PolicyError as e:
            print(f"FAIL {e}")
            failed = True
    return int(failed)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
