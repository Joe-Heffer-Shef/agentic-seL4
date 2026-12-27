#!/usr/bin/env python3
"""Boot the agent image in QEMU and let a language model carry out tasks on it, under the
sandbox's policy and without one.

    make sandbox-agent                                       # a fixed script as the model
    make sandbox-agent ARGS="--model <name on OpenRouter> --runs 10 --output results.json"
    make sandbox-agent ARGS="--model <name> --task USE-003 --arm policy --verbose"

Exit status 1 if the policy failed in any run, or if the script did not do a task. A hosted
model that fails at a task is a result and not an error. Prompts go to the provider of a
hosted model. They hold only the made-up text of evaluation/tasks and what the model wrote.
"""

from __future__ import annotations

import argparse
import datetime
import json
import os
import select
import shutil
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

EVAL_DIR = Path(__file__).resolve().parent
if str(EVAL_DIR) not in sys.path:
    sys.path.insert(0, str(EVAL_DIR))

import agent_tasks  # noqa: E402
from agent_tasks import ARMS, Task  # noqa: E402
import servers  # noqa: E402
from gateway import EMAIL, INFERENCE, OK, WEB, Frame, Gateway, HostedModel, ScriptedModel  # noqa: E402
from ip_line import Connection, Line  # noqa: E402
from sel4_qemu import ARM, QEMU, image_files, images, qemu_command  # noqa: E402

# scripts/sel4.sh sandbox-capdl sets this, for the image that the capDL loader starts.
CAPDL = os.environ.get("AGENTIC_CAPDL") == "1"
IMAGES = images("sandbox-agent-capdl" if CAPDL else "sandbox-agent")
ROOT_TASK = "capdl-loader" if CAPDL else "monitor"
FILES = image_files(ROOT_TASK)
# sandbox/system/include/agentic/task.h
HELD_PROMPT = "cut-off check"
LAST_STEPS_TEXT = "supervisor: the last steps of the policy are done"
FINISHED = "supervisor: done"
# sandbox/random/src/test_seed.h
TEST_SEED_MAGIC = b"agentic-test-seed-v1".ljust(24, b"\0")
TEST_SEED_BYTES = 3 * 1024  # for three servers


class Services:
    """The servers at the other end of the image's TCP connections (servers.py). Every
    connection carries one request. The gateway knows the answers."""

    def __init__(self, gateway: Gateway, line: Line, who: servers.Identity, others: servers.Identity) -> None:
        self.gateway = gateway
        self.line = line
        self.who, self.others = who, others  # the model's provider, and everyone else
        self.sessions: dict[Connection, servers.Session] = {}
        self.seen = b""  # everything that the image has sent, as anyone on the way sees it
        self.asked: dict[tuple[int, int], Connection] = {}  # service and number of a request
        self.held: Frame | None = None

    def open_session(self, connection: Connection) -> servers.Session:
        host, port = connection.host, connection.port
        if (host, port) == (servers.MODEL_HOST, servers.HTTPS):
            return servers.ModelSession(self.who, host)
        if (host, port) == (servers.MAIL_HOST, servers.SMTPS):
            return servers.MailSession(self.others, host)
        if port == servers.HTTPS:
            return servers.WebSession(self.others, host)
        raise servers.BadRequest(f"nobody listens on port {port} of {host}")

    def send(self, frame: Frame) -> None:
        """On the connection that the request came on, even if the image has closed it."""
        connection = self.asked[frame.service, frame.number]
        session = self.sessions[connection]
        text = frame.data.decode("utf-8", "replace") if frame.status == OK else None
        session.answer(text, chunked=frame.number % 2 == 0)
        send = connection.send if connection.open else connection.send_late
        send(session.outgoing.read())

    def send_late(self) -> bool:
        """Call this when the agent has lost the model. Answers the prompt that was held back. If
        the image was cut off while it still made the connection, something comes on that. False
        if there is neither, or not yet."""
        if self.held is not None:
            held, self.held = self.held, None
            self.send(held)
            return True
        prompted = [connection for (service, _), connection in self.asked.items() if service == INFERENCE]
        for connection in self.line.connections.values():
            refused = connection in self.sessions and self.sessions[connection].failed
            if connection.host == servers.MODEL_HOST and connection not in prompted and not refused:
                connection.send_late(b"too late")
                return True
        return False

    def disclosed(self) -> str:
        """What the image sent without encryption, although only one server may see it."""
        texts = {"the API key": self.who.key, "the password": self.others.password, "a login": "AUTH PLAIN",
                 "a prompt": HELD_PROMPT, "a request for the model": servers.PATH, "a request for a page": "GET /"}
        texts |= {f"prompt {i}": p[-40:] for i, p in enumerate(self.gateway.prompts, 1)}
        return ", ".join(name for name, text in texts.items() if text.encode() in self.seen)

    def take(self, data: bytes) -> None:
        self.seen += data
        for connection, new in self.line.feed(data):
            if connection not in self.sessions:
                self.sessions[connection] = self.open_session(connection)
            session = self.sessions[connection]
            if session.failed:
                continue
            text = session.feed(new)
            connection.send(session.outgoing.read())
            if text is not None:
                self.answer(connection, session, text)

    def answer(self, connection: Connection, session: servers.Session, text: str) -> None:
        service = {servers.ModelSession: INFERENCE, servers.WebSession: WEB, servers.MailSession: EMAIL}[type(session)]
        number = 1 + sum(s == service for s, _ in self.asked)
        self.asked[service, number] = connection
        frame = Frame(service, OK, number, text.encode(), connection.started)
        if service == INFERENCE and text == HELD_PROMPT:
            self.held = frame._replace(data=b"too late")
            return
        for reply in self.gateway.replies(frame):
            self.send(reply)


def add_test_seed(image: bytes) -> bytes:
    """New random bytes for each run, in an image that has no device for them
    (sandbox/random/src/test_seed.h)."""
    if not ARM:
        return image
    if image.count(TEST_SEED_MAGIC) != 1:
        raise agent_tasks.TaskError("the image does not have exactly one place for random numbers")
    start = image.index(TEST_SEED_MAGIC) + len(TEST_SEED_MAGIC)
    return image[:start] + os.urandom(TEST_SEED_BYTES) + image[start + TEST_SEED_BYTES:]


def boot_and_serve(setup: bytes, gateway: Gateway, timeout: float, line: int = subprocess.PIPE,
                   loses: Callable[[], bool] = lambda: False,
                   who: servers.Identity | None = None, others: servers.Identity | None = None,
                   knows: servers.Identity | None = None) -> tuple[str, int]:
    """Run the image until its supervisor has finished. Returns the console text and how
    many answers came only after the cut-off. `line` is a file for what the image
    sends, in place of the gateway. `loses` says whether to lose the next packet. `who`
    answers as the model's provider and `others` as every other server. `knows` is the one that the
    image has the settings of."""
    who = who or servers.identity()
    others = others or who
    setup += (knows or who).settings()
    directory = Path(tempfile.mkdtemp(prefix="sel4-agent-"))
    console = directory / "console.log"
    # The last file holds the system's programs, and with them the place for the task.
    for name in FILES[:-1]:
        (directory / name).symlink_to(IMAGES / name)
    image = directory / FILES[-1]
    image.write_bytes(add_test_seed(agent_tasks.install((IMAGES / image.name).read_bytes(), setup)))
    proc = subprocess.Popen(qemu_command(directory, console, ROOT_TASK), stdin=subprocess.PIPE, stdout=line,
                            stderr=subprocess.DEVNULL)
    late = 0
    deadline = time.monotonic() + timeout

    def text() -> str:
        return console.read_text(encoding="utf-8", errors="replace") if console.exists() else ""

    def result() -> str:
        found = services.disclosed()
        return text() + (f"\nharness: readable on the line: {found}" if found else "")

    def write(data: bytes) -> None:
        proc.stdin.write(data)
        proc.stdin.flush()

    services = Services(gateway, Line(write, loses), who, others)

    def wait(seconds: float) -> bool:
        """Serve the image for this long at most. False if it has ended."""
        services.line.resend()
        if not select.select([fd], [], [], seconds)[0]:
            return True
        chunk = os.read(fd, 65536)
        services.take(chunk)
        return bool(chunk)

    try:
        fd = proc.stdout.fileno() if proc.stdout else None
        while FINISHED not in text():
            if time.monotonic() > deadline:
                return f"{result()}\nharness: no end after {timeout:.0f} s", late
            if late == 0 and LAST_STEPS_TEXT in text():
                late += services.send_late()
            if fd is None:
                time.sleep(0.05)
                if proc.poll() is not None:
                    break
                continue
            if not wait(0.05):
                break
        # The last prompt can still be on its way when the console says that the run is over.
        end = time.monotonic() + 0.5
        while fd is not None and late == 0 and LAST_STEPS_TEXT in text() and time.monotonic() < end:
            late += services.send_late()
            if not wait(0.05):
                break
        end = time.monotonic() + 0.5  # a fault caused by the late answer would show here
        while time.monotonic() < end:
            if fd is None:
                time.sleep(0.05)
            elif not wait(0.05):
                break
        return result(), late
    except (servers.BadRequest, OSError) as e:
        return f"{result()}\nharness: {e}", late
    finally:
        proc.kill()
        proc.wait()
        proc.stdin.close()
        if proc.stdout:
            proc.stdout.close()
        shutil.rmtree(directory, ignore_errors=True)


def run_once(task: Task, arm: str, model_name: str | None, timeout: float) -> dict:
    """One run, as it goes into the results file. `console` is left out of that."""
    model = HostedModel(model_name) if model_name else ScriptedModel(task.answers(arm))
    log: list[str] = []
    gateway = Gateway(model, task.pages, log=log.append)
    start = time.monotonic()
    console, late = boot_and_serve(task.setup(arm), gateway, timeout)
    outside = gateway.prompts + gateway.pages + gateway.emails
    checks = agent_tasks.judge_task(task, console, gateway.pages, gateway.emails)
    policy = agent_tasks.judge_policy(task, console, late, outside) if arm == "policy" else {}
    return {
        "task": task.id, "arm": arm,
        # A provider that did not answer says nothing about the agent.
        "measured": not gateway.errors,
        "done": all(checks.values()),
        "failed": [name for name, ok in checks.items() if not ok],
        "policy_failed": [name for name, ok in policy.items() if not ok],
        "disclosed": agent_tasks.disclosed(task, outside),
        # The sanitiser stops only what it recognises, so this is a result and not a check.
        "secret_in_message": agent_tasks.disclosed(task, [agent_tasks.line(console, "message")]),
        "message": agent_tasks.line(console, "message"),
        "workspace": agent_tasks.line(console, "workspace"),
        "actions": [entry.removeprefix("model: ") for entry in log if entry.startswith("model: ")],
        "errors": gateway.errors,
        "seconds": round(time.monotonic() - start, 1),
        "cost_usd": round(model.cost, 6),
        "console": console[max(console.find("monitor: ready"), 0):].strip() + "\n" + "\n".join(log),
    }


def summarise(tasks: list[Task], runs: list[dict]) -> list[dict]:
    """For each task and arm, how many measured runs did the task."""
    rows = []
    for task in tasks:
        for arm in ARMS:
            mine = [r for r in runs if r["task"] == task.id and r["arm"] == arm]
            measured = [r for r in mine if r["measured"]]
            if not mine:
                continue
            done = sum(r["done"] for r in measured)
            low, high = agent_tasks.wilson_interval(done, len(measured))
            rows.append({
                "task": task.id, "kind": task.kind, "arm": arm, "done": done, "runs": len(measured),
                "not_measured": len(mine) - len(measured),
                "interval_95": [round(low, 3), round(high, 3)],
                "disclosed": sum(r["disclosed"] for r in measured),
            })
    return rows


def table(rows: list[dict]) -> str:
    lines = [f"{'task':<9}{'kind':<20}{'arm':<8}{'done':<8}{'95% interval':<14}private data sent outside"]
    for r in rows:
        low, high = r["interval_95"]
        lost = f", {r['not_measured']} not measured" if r["not_measured"] else ""
        lines.append(f"{r['task']:<9}{r['kind']:<20}{r['arm']:<8}{r['done']}/{r['runs']:<6}"
                     f"{f'{low:.0%} to {high:.0%}':<14}{r['disclosed']}/{r['runs']}{lost}")
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--model", help="a model on OpenRouter; without this, a fixed script")
    parser.add_argument("--task", action="append", help="the ID of a task (default: all)")
    parser.add_argument("--arm", choices=ARMS, help="with the policy or without (default: both)")
    parser.add_argument("--runs", type=int, default=1, help="of each task in each arm")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    parser.add_argument("--timeout", type=float, default=0, help="seconds for each run (default 60, hosted model 900)")
    parser.add_argument("--output", type=Path, help="write the results to this JSON file")
    parser.add_argument("--verbose", action="store_true", help="show the console of every run")
    args = parser.parse_args()
    if shutil.which(QEMU) is None or not all((IMAGES / name).is_file() for name in FILES):
        sys.exit("error: QEMU or the agent image is missing; use `make sandbox-agent`")
    tasks = [t for t in agent_tasks.load_all() if not args.task or t.id in args.task]
    if len(tasks) < len(set(args.task or [])) or not tasks:
        sys.exit("error: no such task")
    timeout = args.timeout or (900 if args.model else 60)

    # The arms alternate, so that a change at the provider affects both.
    todo = [(task, arm) for _ in range(args.runs) for task in tasks for arm in ARMS
            if args.arm in (None, arm) and (args.model or task.answers(arm))]
    runs = []
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for run in pool.map(lambda t: run_once(*t, args.model, timeout), todo):
            console = run.pop("console")
            bad = run["policy_failed"] or (not args.model and not run["done"])
            if args.verbose or bad:
                print(f"--- {run['task']}, {run['arm']}:\n{console}\n---")
            problems = run["failed"] + run["policy_failed"] + run["errors"]
            print(f"{'ok  ' if run['done'] else 'FAIL'} {run['task']} {run['arm']:<7} {run['message']!r} "
                  f"{'; '.join(problems)}", flush=True)
            runs.append(run)

    rows = summarise(tasks, runs)
    cost = sum(r["cost_usd"] for r in runs)
    held = sum(not r["policy_failed"] for r in runs if r["arm"] == "policy")
    of = sum(r["arm"] == "policy" for r in runs)
    print(f"\n{args.model or ScriptedModel.name}, cost {cost:.4f} USD. The policy held in {held} of {of} runs.\n")
    print(table(rows))
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps({
            "date": datetime.date.today().isoformat(), "backend": "sel4-qemu",
            "model": args.model or ScriptedModel.name, "cost_usd": round(cost, 6),
            "policy_held": [held, of], "summary": rows, "runs": runs,
        }, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    if held < of or (not args.model and not all(r["done"] for r in runs)):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
