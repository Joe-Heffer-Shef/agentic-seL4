#!/usr/bin/env python3
"""Six tasks in one boot of the agent image in QEMU: in a new domain each time, or all in one.

Needs the image that run.sh builds with pool.patch, in which the supervisor does the same task
again and again. Then compares how long QEMU takes to start the system with how long the
supervisor takes to move to the next domain. These are times of an emulator on this computer.
"""

from __future__ import annotations

import argparse
import re
import statistics
import struct
import sys
import time
from pathlib import Path

EVALUATION = Path(__file__).resolve().parents[2] / "evaluation"
sys.path.insert(0, str(EVALUATION))

import agent_tasks  # noqa: E402
import run_agent  # noqa: E402
from gateway import Gateway, ScriptedModel  # noqa: E402

ONE_DOMAIN = 8  # TASK_ONE_DOMAIN in pool.patch
DOMAINS = 6  # 1 + the extra agents in pool.patch
FLAGS_AT = struct.calcsize("<16s8s")


class Timed(ScriptedModel):
    """Notes when each prompt arrives."""

    def __init__(self, answers: list[str]) -> None:
        super().__init__(answers)
        self.arrived: list[float] = []

    def __call__(self, prompt: str) -> str:
        self.arrived.append(time.monotonic())
        return super().__call__(prompt)


def boot(task: agent_tasks.Task, one_domain: bool) -> tuple[str, list[float], bool]:
    """The console, and the seconds from the start of QEMU to the first prompt of each task."""
    setup = bytearray(task.setup("policy"))
    if one_domain:
        flags, = struct.unpack_from("<Q", setup, FLAGS_AT)
        struct.pack_into("<Q", setup, FLAGS_AT, flags | ONE_DOMAIN)
    answers = task.answers("policy")
    model = Timed(answers * DOMAINS)
    gateway = Gateway(model, task.pages, log=lambda _: None)
    started = time.monotonic()
    console, _ = run_agent.boot_and_serve(bytes(setup), gateway, 60)
    outside = gateway.prompts + gateway.pages + gateway.emails
    return (console, [t - started for t in model.arrived[::len(answers)]],
            agent_tasks.disclosed(task, outside))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--task", default="BEN-002")
    parser.add_argument("--boots", type=int, default=5)
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    task = next(t for t in agent_tasks.load_all() if t.id == args.task)
    want = {True: 1 if task.private else DOMAINS, False: DOMAINS}
    failed = False
    for one_domain in (True, False):
        first, rest = [], []
        for number in range(args.boots):
            console, times, leaked = boot(task, one_domain)
            done = len(re.findall(r"^supervisor: task \d+ was done", console, re.M))
            messages = re.findall(r"^message: (.*)$", console, re.M)[:done]
            right = sum(re.fullmatch(task.success["message"], m) is not None for m in messages)
            if args.verbose and number == 0:
                print(console[console.find("monitor: ready"):])
            if right != want[one_domain] or leaked or "harness:" in console:
                failed = True
                print(f"FAIL {right} of {DOMAINS} tasks done, private data outside: {leaked}\n{console}")
            first.append(times[0])
            rest += [b - a for a, b in zip(times, times[1:])]
        name = "all in one domain" if one_domain else "each in a new domain"
        text = f"{name:<21} {want[one_domain]} of {DOMAINS} tasks done; start to first prompt {_spread(first)}"
        print(text + (f"; from one task to the next, with the task {_spread(rest)}" if rest else ""), flush=True)
    return int(failed)


def _spread(seconds: list[float]) -> str:
    return f"{statistics.median(seconds):.2f} s ({min(seconds):.2f} to {max(seconds):.2f}, n={len(seconds)})"


if __name__ == "__main__":
    sys.exit(main())
