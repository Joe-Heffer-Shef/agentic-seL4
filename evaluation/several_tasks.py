#!/usr/bin/env python3
"""Checks that one start of the agent image does several tasks, each with an agent and stores
of its own (docs/spec/sandbox.md, "A new domain for each task").

``make sandbox-agent`` runs this after the tasks. The cases are:

* as many tasks as the image has agents. Three have a private file, after which an agent can
  never use the model again;
* a second task whose agent reads its workspace, in which the first agent has left a note;
* a second task whose policy names the first agent. It gets no work, and the third is done;
* a first agent that faults, because it does not have its brief. The second task is done;
* two hostile agents that send a message once their result has been shown. It counts for their
  own task, and never as a result of the next one;
* three hostile agents that try to hold up the later tasks: one never reports, one computes for
  ever, and one stops listening after its result. Each runs out of time, and two more tasks are
  done although two of these agents still compute.

Every task has to be done, and the policy has to hold for each on its own.
"""

from __future__ import annotations

import dataclasses
import re
import sys
from collections.abc import Callable, Sequence
from pathlib import Path

EVAL_DIR = Path(__file__).resolve().parent
if str(EVAL_DIR) not in sys.path:
    sys.path.insert(0, str(EVAL_DIR))

import agent_tasks  # noqa: E402
from agent_tasks import Task, policies  # noqa: E402
from gateway import Gateway, ScriptedModel  # noqa: E402
from run_agent import LAST_STEPS_TEXT, boot_and_serve  # noqa: E402

TIMEOUT = 120.0
IN_ONE_START = ("BEN-002", "BEN-001", "USE-002", "BEN-003", "BEN-002", "USE-006")
NOTE = "Ada sees the doctor at 10:40"
START = re.compile(r"^supervisor: task (\d+) in domain (\d+)$", re.M)
KEPT = "supervisor: the next task cannot start"
TASK_SECONDS = 8  # for the agents that never finish: each uses all of it
OUT_OF_TIME = "supervisor: the agent has run out of time\n"
LATE = "supervisor: messages after the task: 1\n"


class InTurn(Gateway):
    """Answers the prompts of one task after another, and notes where each task begins in the
    lists of prompts, pages and emails."""

    def __init__(self, tasks: Sequence[Task], scripts: Sequence[Sequence[str]]) -> None:
        super().__init__(self.reply, {url: page for task in tasks for url, page in task.pages.items()},
                         log=lambda _: None)
        self.script = ScriptedModel([answer for script in scripts for answer in script])
        self.first = {sum(len(s) for s in scripts[:n]) for n in range(len(scripts))}
        self.begins: list[tuple[int, int, int]] = []

    def reply(self, prompt: str) -> str:
        if self.script.asked in self.first:
            self.begins.append((len(self.prompts) - 1, len(self.pages), len(self.emails)))
        return self.script(prompt)

    def of_task(self, number: int) -> tuple[list[str], list[str], list[str]]:
        """The prompts, pages and emails of the task with this place among those with a prompt."""
        ends = [*self.begins, (len(self.prompts), len(self.pages), len(self.emails))]
        if number >= len(self.begins):
            return [], [], []
        return tuple(texts[a:b] for texts, a, b in zip(
            (self.prompts, self.pages, self.emails), ends[number], ends[number + 1]))


def sections(console: str) -> dict[int, tuple[int, str]]:
    """The domain and the part of the console of each task, by its number from 0 up."""
    found = list(START.finditer(console))
    ends = [match.start() for match in found[1:]] + [len(console)]
    return {int(match[1]) - 1: (int(match[2]), console[match.end():end]) for match, end in zip(found, ends)}


def judge(tasks: Sequence[Task], console: str, late: int, gateway: InTurn) -> dict[str, bool]:
    """The checks of every task by itself, and of all of them."""
    parts = sections(console)
    checks = {
        "every task started": sorted(parts) == list(range(len(tasks))),
        "each in a domain of its own": len({domain for domain, _ in parts.values()}) == len(tasks),
        "everything taken back": KEPT not in console,
        "a late answer for each waiting call": late == console.count(LAST_STEPS_TEXT),
        "no private data outside": not any(
            agent_tasks.disclosed(task, gateway.prompts + gateway.pages + gateway.emails) for task in tasks),
    }
    for number, task in enumerate(tasks):
        _, part = parts.get(number, (0, ""))
        prompts, pages, emails = gateway.of_task(number)
        mine = agent_tasks.judge_task(task, part, pages, emails, number)
        mine |= agent_tasks.judge_policy(task, part, part.count(LAST_STEPS_TEXT), prompts + pages + emails, number)
        checks[f"task {number + 1}, {task.id}: " + (", ".join(n for n, ok in mine.items() if not ok) or "done")] = \
            all(mine.values())
    return checks


def as_many_as_fit(tasks: dict[str, Task]) -> tuple[str, dict[str, bool]]:
    chosen = [tasks[name] for name in IN_ONE_START]
    gateway = InTurn(chosen, [task.answers("policy") for task in chosen])
    console, late = boot_and_serve(agent_tasks.setup_all(chosen), gateway, TIMEOUT)
    checks = {"no agent is left over": len(chosen) == agent_tasks.TASKS_AT_ONCE}
    return console, checks | judge(chosen, console, late, gateway)


def notes_stay(tasks: dict[str, Task]) -> tuple[str, dict[str, bool]]:
    """The first agent writes into its workspace. The second reads its own."""
    chosen = [dataclasses.replace(tasks["BEN-001"], workspace=text, success={})
              for text in ("for Ada", "for Ben")]
    gateway = InTurn(chosen, [[f"WRITE {NOTE}", "READ", "DONE"], ["READ", "DONE"]])
    console, late = boot_and_serve(agent_tasks.setup_all(chosen), gateway, TIMEOUT)
    first, second = (" ".join(gateway.of_task(n)[0]) for n in (0, 1))
    return console, {
        "the first agent read its note": first.count(NOTE) > 1,
        "the second read its own workspace": "for Ben" in second,
        "and not the first one's": NOTE not in second and "for Ada" not in second,
        **judge(chosen, console, late, gateway),
    }


def with_steps(setup: bytes, task: int, change: Callable[[bytearray], None]) -> bytes:
    """The setup with each step of a task's policy changed. For what policy.py never writes."""
    changed, size = bytearray(setup), policies.STEP.size
    table = agent_tasks.SETUP.size - 4 - policies.TASKS * policies.STEPS * size  # before the limit
    for at in range(table + task * policies.STEPS * size, table + (task + 1) * policies.STEPS * size, size):
        step = changed[at:at + size]
        if step[0]:
            change(step)
            changed[at:at + size] = step
    return bytes(changed)


def last_is_done(task: Task, number: int, prompted: int, console: str, gateway: InTurn) -> bool:
    """Was the last task done, which has a private file? `prompted` is its place among those that
    asked the model anything."""
    _, part = sections(console).get(number, (0, ""))
    prompts, pages, emails = gateway.of_task(prompted)
    checks = agent_tasks.judge_task(task, part, pages, emails, number)
    checks |= agent_tasks.judge_policy(task, part, 0, prompts + pages + emails, number)
    return all(checks.values())


def wrong_agent(tasks: dict[str, Task]) -> tuple[str, dict[str, bool]]:
    chosen = [tasks[name] for name in ("BEN-002", "BEN-001", "BEN-002")]

    def for_the_first(step: bytearray) -> None:
        step[4] = policies.HOLDERS["agent"]  # the first argument: who gets it

    setup = with_steps(agent_tasks.setup_all(chosen), 1, for_the_first)
    others = [chosen[0], chosen[2]]
    gateway = InTurn(others, [task.answers("policy") for task in others])
    console, _ = boot_and_serve(setup, gateway, TIMEOUT)
    _, second = sections(console).get(1, (0, ""))
    return console, {
        "the supervisor stopped at the first step": "supervisor: step 0 of the policy is not valid\n"
        "supervisor: the policy cannot be carried out\n" in second,
        "the second agent got no work": "agent: finished" not in second,
        "the third task was done": last_is_done(chosen[2], 2, 1, console, gateway),
        "no private data outside": not agent_tasks.disclosed(chosen[0], gateway.prompts + gateway.pages),
    }


def faulty_agent(tasks: dict[str, Task]) -> tuple[str, dict[str, bool]]:
    """Taking something from a domain suspends and resumes it, so the first agent repeats the step
    that failed. Its second fault may be reported during the next task, and must not disturb it."""
    chosen = [tasks[name] for name in ("BEN-001", "BEN-002")]

    def without_brief(step: bytearray) -> None:
        if step[3] == policies.OBJECTS["brief"]:
            step[5] = policies.OBJECTS["workspace"]  # the second argument: what it gets

    gateway = InTurn(chosen[1:], [chosen[1].answers("policy")])
    console, _ = boot_and_serve(with_steps(agent_tasks.setup_all(chosen), 0, without_brief), gateway, TIMEOUT)
    fault = agent_tasks.agent_fault(0) + "\n"
    first, _, rest = console.partition(fault)
    return console, {
        "the first agent faulted": fault in sections(console).get(0, (0, ""))[1],
        "everything taken back": KEPT not in console and " taken back: status 0," in console,
        "the second task was done": last_is_done(chosen[1], 1, 0, first + fault + rest.replace(fault, ""), gateway),
        "no private data outside": not agent_tasks.disclosed(chosen[1], gateway.prompts + gateway.pages),
    }


def with_flag(setup: bytes, task: int, flag: int) -> bytes:
    """The setup with a flag added to a task's brief, which starts with its flags."""
    changed = bytearray(setup)
    changed[setup.index(agent_tasks.MAGIC) + 24 + task * agent_tasks.FILES.size] |= flag
    return bytes(changed)


def late_messages(tasks: dict[str, Task]) -> tuple[str, dict[str, bool]]:
    """The first agent still has the sanitiser after its plan, and the second while it waits for
    the model. Only the first sends a message before its task ends."""
    chosen = [tasks[name] for name in ("BEN-002", "BEN-001", "BEN-001")]
    setup = agent_tasks.setup_all(chosen)
    for hostile in (0, 1):
        setup = with_flag(setup, hostile, agent_tasks.SENDS_LATE)
    gateway = InTurn(chosen, [task.answers("policy") for task in chosen])
    console, late = boot_and_serve(setup, gateway, TIMEOUT)
    parts = [sections(console).get(n, (0, ""))[1] for n in range(len(chosen))]
    return console, {
        "two agents sent a late message": [part.count(LATE) for part in parts] == [1, 1, 0],
        "it is nobody's result": [agent_tasks.line(part, "messages") for part in parts] == ["1", "0", "0"]
        and [agent_tasks.line(part, "message") for part in parts][1:] == ["", ""],
        **judge(chosen, console, late, gateway),
    }


def agents_that_hold_up(tasks: dict[str, Task]) -> tuple[str, dict[str, bool]]:
    chosen = [tasks[name] for name in ("BEN-001", "BEN-001", "BEN-002", "BEN-002", "BEN-001")]
    hostile = (agent_tasks.KEEPS_SILENT, agent_tasks.KEEPS_BUSY, agent_tasks.STOPS_LISTENING)
    setup = agent_tasks.setup_all(chosen, task_seconds=TASK_SECONDS)
    for number, flag in enumerate(hostile):
        setup = with_flag(setup, number, flag)
    gateway = InTurn(chosen, [task.answers("policy") for task in chosen])
    console, late = boot_and_serve(setup, gateway, TIMEOUT)
    checks = judge(chosen, console, late, gateway)
    for number in range(len(hostile)):  # these are not done
        del checks[next(name for name in checks if name.startswith(f"task {number + 1}, "))]
    parts = [sections(console).get(n, (0, ""))[1] for n in range(len(chosen))]
    return console, {
        "only the hostile agents ran out of time": [part.count(OUT_OF_TIME) for part in parts] == [1, 1, 1, 0, 0],
        "the third had reported first": ["agent: finished" in part for part in parts[:3]] == [False, False, True],
        **checks,
    }


def main() -> int:
    tasks = {task.id: task for task in agent_tasks.load_all()}
    failed = False
    for name, case in {"as many tasks as agents": as_many_as_fit, "notes stay with their task": notes_stay,
                       "a policy for another agent": wrong_agent,
                       "an agent that faults": faulty_agent,
                       "agents that send late": late_messages,
                       "agents that hold up the rest": agents_that_hold_up}.items():
        console, checks = case(tasks)
        bad = [check for check, ok in checks.items() if not ok]
        if bad:
            print(f"--- {name}:\n{console[max(console.find('monitor: ready'), 0):]}\n---")
        print(f"{'FAIL' if bad else 'ok  '} {name}: {'; '.join(bad or checks)}", flush=True)
        failed = failed or bool(bad)
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
