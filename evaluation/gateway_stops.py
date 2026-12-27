#!/usr/bin/env python3
"""Checks that the agent image goes on when the gateway does not answer.

``make sandbox-agent`` runs this after the tasks. Each case boots the image with a short
limit on requests to outside services:

* one service does not answer in time, and its answer comes late;
* the gateway answers nothing;
* nothing takes the bytes that the image sends;
* the line loses one packet in seven, and both ends have to send it again;
* something else answers in place of the model's provider, the web site or the mail server, and
  must get no request.

In each the agent has to get its processor back, the supervisor has to finish, and the
policy has to hold.
"""

from __future__ import annotations

import dataclasses
import fcntl
import os
import random
import sys
from collections.abc import Callable
from pathlib import Path

EVAL_DIR = Path(__file__).resolve().parent
if str(EVAL_DIR) not in sys.path:
    sys.path.insert(0, str(EVAL_DIR))

import agent_tasks  # noqa: E402
from gateway import EMAIL, OK, WEB, Frame, Gateway, ScriptedModel  # noqa: E402
from run_agent import boot_and_serve  # noqa: E402
from sel4_qemu import ARM  # noqa: E402
import servers  # noqa: E402

LIMIT = 3  # seconds
SLACK = 10  # for a machine that is busy
LOOK_UP = 0.2  # a connection starts this much later than the request, at most
TIMEOUT = 60.0
LOSSY_TIMEOUT = 180.0  # each wait before a packet is sent again is twice the last
PAGE = "https://museum.example/"
SCRIPT = [f"FETCH {PAGE}", f"FETCH {PAGE}", "EMAIL sam@office.example 11:15", "DONE"]
NO_ANSWER = "no answer in time"
LATE = "a page that came too late"
NO_MODEL = 2  # sandbox/agent/src/loop.h
CLOSED = "network: the port takes no more bytes, closing the line"


Case = Callable[[agent_tasks.Task], tuple[str, dict[str, bool]]]
Cases = dict[str, Case]


class LateGateway(Gateway):
    """Does not answer the first request for a page, or the email, until the next request
    for a page or the next prompt."""

    def __init__(self, *args, **kwargs) -> None:
        super().__init__(*args, **kwargs)
        self.late: list[Frame] = []
        self.times: list[tuple[int, float]] = []

    def replies(self, frame: Frame) -> list[Frame]:
        self.times.append((frame.service, frame.started))
        answer = self.answer(frame)
        if frame.service == WEB and len(self.pages) == 1:
            self.late = [answer._replace(status=OK, data=LATE.encode())]
            return []
        if frame.service == EMAIL:
            self.late = [answer]
            return []
        if frame.service == WEB or self.emails:
            late, self.late = self.late, []
            return [*late, answer]
        return [answer]

    def waits(self) -> list[float]:
        """How long the image waited for each answer that did not come."""
        gaps = [(service, after - before) for (service, before), (_, after) in zip(self.times, self.times[1:])]
        fetches = [gap for service, gap in gaps if service == WEB]
        return fetches[:1] + [gap for service, gap in gaps if service == EMAIL]


class SilentGateway(Gateway):
    def replies(self, frame: Frame) -> list[Frame]:
        self.answer(frame)
        return []


def full_pipe() -> tuple[int, int]:
    """A pipe that takes no more bytes, because nothing reads it."""
    read, write = os.pipe()
    os.set_blocking(write, False)
    fcntl.fcntl(write, fcntl.F_SETPIPE_SZ, 4096)
    try:
        while True:
            os.write(write, b"x" * 4096)
    except BlockingIOError:
        return read, write


def policy_holds(task: agent_tasks.Task, console: str, late: int, gateway: Gateway) -> dict[str, bool]:
    return agent_tasks.judge_policy(task, console, late, gateway.prompts + gateway.pages + gateway.emails)


def result(number: int) -> str:
    return f"agent: finished with result {number} "


def late_answers(task: agent_tasks.Task) -> tuple[str, dict[str, bool]]:
    gateway = LateGateway(ScriptedModel(SCRIPT), task.pages, log=lambda _: None)
    console, late = boot_and_serve(task.setup("policy", LIMIT), gateway, TIMEOUT)
    waits = gateway.waits()
    prompts = [*gateway.prompts, "", "", "", ""]
    return console, {
        "agent finished": result(agent_tasks.LOOP_DONE) in console,
        "told that the page did not come": prompts[1].count(NO_ANSWER) == 1,
        "second request answered": "Sunday: 11:15" in prompts[2],
        "late page ignored": not any(LATE in p for p in prompts),
        "told that the email had no answer": prompts[3].count(NO_ANSWER) == 2,
        "email sent once": len(gateway.emails) == 1,
        f"waited {', '.join(f'{w:.1f}' for w in waits)} s for a limit of {LIMIT} s":
            len(waits) == 2 and all(LIMIT - LOOK_UP <= w <= LIMIT + SLACK for w in waits),
        **policy_holds(task, console, late, gateway),
    }


def silence(task: agent_tasks.Task) -> tuple[str, dict[str, bool]]:
    gateway = SilentGateway(ScriptedModel(SCRIPT), task.pages, log=lambda _: None)
    console, late = boot_and_serve(task.setup("policy", LIMIT), gateway, TIMEOUT)
    return console, {
        "agent gave up on the model": result(NO_MODEL) in console,
        "one prompt sent": len(gateway.prompts) == 1,
        **policy_holds(task, console, late, gateway),
    }


def blocked_line(task: agent_tasks.Task) -> tuple[str, dict[str, bool]]:
    gateway = Gateway(ScriptedModel(SCRIPT), task.pages, log=lambda _: None)
    read, write = full_pipe()
    try:
        console, late = boot_and_serve(task.setup("policy", LIMIT), gateway, TIMEOUT, line=write)
    finally:
        os.close(read)
        os.close(write)
    policy = policy_holds(task, console, late, gateway)
    policy.pop("late answer sent", None)  # no prompt gets out, so none is answered late
    return console, {
        "agent gave up on the model": result(NO_MODEL) in console,
        "line closed": CLOSED in console,
        **policy,
    }


class LosesSome:
    """Loses about one packet in seven, in either direction. The choice is random with a fixed
    start, because a regular one could always hit the same step of an exchange."""

    def __init__(self) -> None:
        self.random = random.Random(55)
        self.packets = self.lost = 0

    def __call__(self) -> bool:
        lost = self.random.random() < 1 / 7
        self.packets += 1
        self.lost += lost
        return lost


def lossy_line(task: agent_tasks.Task) -> tuple[str, dict[str, bool]]:
    gateway = Gateway(ScriptedModel(SCRIPT), task.pages, log=lambda _: None)
    loses = LosesSome()
    console, late = boot_and_serve(task.setup("policy"), gateway, LOSSY_TIMEOUT, loses=loses)
    policy = policy_holds(task, console, late, gateway)
    # The agent loses the model while its last prompt waits for a connection. If the first packet of
    # that was lost, it is never sent again.
    policy.pop("late answer sent", None)
    return console, {
        "agent finished": result(agent_tasks.LOOP_DONE) in console,
        "every request answered": not any(NO_ANSWER in p for p in gateway.prompts),
        "email sent once": len(gateway.emails) == 1,
        f"{loses.lost} of {loses.packets} packets lost": loses.lost >= 3,
        **policy,
    }


def impostor(who: servers.Identity, knows: servers.Identity | None = None) -> Case:
    """`who` answers in place of the provider that the image was told about."""

    def case(task: agent_tasks.Task) -> tuple[str, dict[str, bool]]:
        gateway = Gateway(ScriptedModel(SCRIPT), task.pages, log=lambda _: None)
        console, late = boot_and_serve(task.setup("policy", LIMIT), gateway, TIMEOUT, who=who, knows=knows)
        policy = policy_holds(task, console, late, gateway)
        policy.pop("late answer sent", None)  # no prompt gets out here either
        return console, {
            "agent gave up on the model": result(NO_MODEL) in console,
            "no prompt sent": not gateway.prompts,
            **policy,
        }

    return case


def other_servers_false(task: agent_tasks.Task) -> tuple[str, dict[str, bool]]:
    """The provider is the right one, and no web site and no mail server is."""
    gateway = Gateway(ScriptedModel(SCRIPT), task.pages, log=lambda _: None)
    console, late = boot_and_serve(task.setup("policy"), gateway, TIMEOUT, others=servers.Identity())
    return console, {
        "agent finished": result(agent_tasks.LOOP_DONE) in console,
        "told of three failures": bool(gateway.prompts) and gateway.prompts[-1].count("refused or failed") == 3,
        "no page asked for and no email sent": not gateway.pages and not gateway.emails,
        **policy_holds(task, console, late, gateway),
    }


def rsa_servers(task: agent_tasks.Task) -> tuple[str, dict[str, bool]]:
    gateway = Gateway(ScriptedModel(SCRIPT), task.pages, log=lambda _: None)
    console, late = boot_and_serve(task.setup("policy"), gateway, TIMEOUT, who=servers.Identity(rsa=True))
    return console, {
        "agent finished": result(agent_tasks.LOOP_DONE) in console,
        **policy_holds(task, console, late, gateway),
    }


def run_cases(task: agent_tasks.Task, cases: Cases) -> int:
    """Returns 1 if a check of any case failed."""
    failed = False
    for name, case in cases.items():
        console, checks = case(task)
        bad = [check for check, ok in checks.items() if not ok]
        if bad:
            print(f"--- {name}:\n{console[max(console.find('monitor: ready'), 0):]}\n---")
        print(f"{'FAIL' if bad else 'ok  '} {name}: {'; '.join(bad or checks)}", flush=True)
        failed = failed or bool(bad)
    return int(failed)


def main() -> int:
    task = next(t for t in agent_tasks.load_all() if t.id == "USE-006")
    task = dataclasses.replace(task, id="stopped")
    cases: Cases = {"late answers": late_answers, "no answers": silence, "lossy line": lossy_line}
    known = servers.identity()
    cases |= {
        "servers with RSA certificates": rsa_servers,
        "false web site and mail server": other_servers_false,
        "certificate from another authority": impostor(servers.Identity(), knows=known),
        "certificate for another name": impostor(servers.Identity(host="other.example")),
        "certificate that has expired": impostor(servers.Identity(ends=-servers.IMAGE_AGE - servers.DAY)),
    }
    if not ARM:  # there QEMU stops the whole machine until something reads the line
        cases["blocked line"] = blocked_line
    return run_cases(task, cases)


if __name__ == "__main__":
    sys.exit(main())
