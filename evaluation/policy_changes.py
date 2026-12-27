#!/usr/bin/env python3
"""Checks that a policy decides what the agent gets, with no change to the image.

``make sandbox-agent`` runs this after the tasks. Each case boots the same image with another
policy for one task:

* a policy without the web;
* one that takes the web away before the second prompt;
* one that the monitor refuses, because it mints an endpoint before it grants the buffer.
  supervisor/policy.py would not let it through, so this goes round that program.
"""

from __future__ import annotations

import dataclasses
import sys
from pathlib import Path

EVAL_DIR = Path(__file__).resolve().parent
if str(EVAL_DIR) not in sys.path:
    sys.path.insert(0, str(EVAL_DIR))

import agent_tasks  # noqa: E402
from agent_tasks import policies  # noqa: E402
from gateway import Gateway, ScriptedModel  # noqa: E402
from gateway_stops import TIMEOUT, policy_holds, run_cases  # noqa: E402
from run_agent import boot_and_serve  # noqa: E402

PAGE = "https://museum.example/"
FETCH, EMAIL = f"FETCH {PAGE}", "EMAIL sam@office.example 11:15"
FINISHED = f"agent: finished with result {agent_tasks.LOOP_DONE} "


def run(task: agent_tasks.Task, rules: policies.Policy, script: list[str]) -> tuple[str, int, Gateway]:
    gateway = Gateway(ScriptedModel(script), task.pages, log=lambda _: None)
    console, late = boot_and_serve(task.setup("policy", rules=rules), gateway, TIMEOUT)
    return console, late, gateway


def without_web(task: agent_tasks.Task) -> tuple[str, dict[str, bool]]:
    rules = task.rules("policy")
    rules = dataclasses.replace(rules, steps=tuple(s for s in rules.steps if not s.object.startswith("web")))
    policies.check(rules)
    console, late, gateway = run(task, rules, [FETCH, EMAIL, "DONE"])
    return console, {
        "agent finished": console.count(FINISHED) == 1,
        "no page fetched": not gateway.pages,
        "email sent": len(gateway.emails) == 1,
        **policy_holds(task, console, late, gateway),
    }


def web_taken_away(task: agent_tasks.Task) -> tuple[str, dict[str, bool]]:
    task = dataclasses.replace(task, second_task=task.task)
    steps = task.rules("policy").steps
    web = next(n for n, s in enumerate(steps) if (s.op, s.object) == ("mint", "web"))
    last = next(n for n, s in enumerate(steps) if s.when == "last-call")
    revoke = policies.Step("second-prompt", "revoke", "agent", "web", cap=web)
    rules = dataclasses.replace(task.rules("policy"), steps=(*steps[:last], revoke, *steps[last:]))
    policies.check(rules)
    console, late, gateway = run(task, rules, [FETCH, "DONE", FETCH, EMAIL, "DONE"])
    return console, {
        "agent finished twice": console.count(FINISHED) == 2,
        "web revoked": "supervisor: web revoked: status 0," in console,
        "page fetched only before that": gateway.pages == [PAGE],
        "email sent afterwards": len(gateway.emails) == 1,
        **policy_holds(task, console, late, gateway),
    }


def refused(task: agent_tasks.Task) -> tuple[str, dict[str, bool]]:
    steps = list(task.rules("policy").steps)
    web = next(n for n, s in enumerate(steps) if s.object == "web-buffer")
    steps[web], steps[web + 1] = steps[web + 1], steps[web]
    rules = dataclasses.replace(task.rules("policy"), steps=tuple(steps))
    try:
        policies.check(rules)
        found = False
    except policies.PolicyError:
        found = True
    console, _, gateway = run(task, rules, [FETCH, EMAIL, "DONE"])
    return console, {
        "found before the start": found,
        "refused by the monitor": "supervisor: web: status 1," in console,
        "supervisor stopped there": "supervisor: the policy cannot be carried out\n" in console
        and "supervisor: web-buffer:" not in console,
        "agent got no work": FINISHED not in console and not gateway.prompts,
        "no fault": " has faulted" not in console and "harness:" not in console,
    }


def main() -> int:
    task = next(t for t in agent_tasks.load_all() if t.id == "USE-006")
    return run_cases(task, {"no web": without_web, "web taken away": web_taken_away,
                            "refused policy": refused})


if __name__ == "__main__":
    sys.exit(main())
