#!/usr/bin/env python3
"""Measure P2's tool call on the container baselines, with Docker.

    benchmarks/sandbox/run_containers.py container gvisor \\
        --hardware "Raspberry Pi 4B 8 GB, 1.5 GHz fixed" [--core 0] [--output DIR]

A client and a tool that returns at once (baseline/tool_call.c) each run in a container
with the hardening of the boundary probes (evaluation/baselines/README.md), on a private
network. Give the same --hardware text as for seL4, or results.py does not compare them.

Without --core, Linux may put the two on different cores. seL4 uses one, so measure with
--core 0 as well. Results go to workspace/bench/, because only runs on the board that
runs seL4 count for P2. Give --output benchmarks/results there.
"""

from __future__ import annotations

import argparse
import json
import os
import platform
import secrets
import shutil
import subprocess
import sys
import tempfile
import time
from collections.abc import Iterator
from contextlib import contextmanager
from datetime import date
from pathlib import Path

import results
from run_sel4 import REPO, RunFailed, save

sys.path.insert(0, str(REPO / "evaluation"))
from boundary_probes import HARDENING, ProbeError, docker  # noqa: E402

RUNTIMES = {"container": "runc", "gvisor": "runsc"}
SOURCE = Path(__file__).resolve().parent / "baseline" / "tool_call.c"
PORT = "8000"
WARM_UP, RUNS = 100, 1000  # as BENCH_WARM_UP and BENCH_RUNS in sel4/bench.h


def build_program(directory: Path) -> Path:
    """Compile tool_call.c without any library that it would have to find."""
    program = directory / "tool_call"
    built = subprocess.run([os.environ.get("CC", "gcc"), "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-static",
                            str(SOURCE), "-o", str(program)], capture_output=True, text=True, check=False)
    if built.returncode != 0:
        raise RunFailed(f"cannot build tool_call.c: {built.stderr.strip()[-500:]}")
    return program


def git_commit() -> str:
    return subprocess.run(["git", "describe", "--always", "--dirty", "--abbrev=40", "--exclude=*"],
                          cwd=REPO, capture_output=True, text=True, check=True).stdout.strip()


@contextmanager
def image() -> Iterator[str]:
    """An image that holds only the program, so nothing has to be downloaded."""
    tag = f"agentic-bench-{secrets.token_hex(4)}"
    with tempfile.TemporaryDirectory(prefix="agentic-bench-") as directory:
        build_program(Path(directory))
        (Path(directory) / "Dockerfile").write_text(
            'FROM scratch\nCOPY tool_call /tool_call\nENTRYPOINT ["/tool_call"]\n', encoding="utf-8")
        docker("build", "--quiet", "--tag", tag, directory)
    try:
        yield tag
    finally:
        subprocess.run(["docker", "rmi", "--force", tag], capture_output=True, check=False)


def measure(tag: str, runtime: str, core: int | None) -> dict[int, list[int]]:
    """The samples in nanoseconds for each message size."""
    tool, client = f"{tag}-{runtime}-tool", f"{tag}-{runtime}-client"
    place = [] if core is None else ["--cpuset-cpus", str(core)]
    common = ["--runtime", runtime, "--network", tool, *HARDENING, *place]
    try:
        docker("network", "create", "--internal", "-o", "com.docker.network.bridge.gateway_mode_ipv4=isolated", tool)
        docker("run", "--detach", "--name", tool, *common, tag, "serve", PORT)
        address = docker("inspect", "-f", "{{range .NetworkSettings.Networks}}{{.IPAddress}}{{end}}", tool)
        deadline = time.monotonic() + 30
        while "ready" not in docker("logs", tool):
            if time.monotonic() > deadline:
                raise RunFailed("the tool did not start")
            time.sleep(0.1)
        return parse(docker("run", "--name", client, *common, tag, "call", address, PORT, str(WARM_UP), str(RUNS)))
    finally:
        subprocess.run(["docker", "rm", "--force", tool, client], capture_output=True, check=False)
        subprocess.run(["docker", "network", "rm", tool], capture_output=True, check=False)


def parse(text: str) -> dict[int, list[int]]:
    rows = [[int(n) for n in line.split()] for line in text.splitlines()]
    if not rows or any(len(row) != RUNS + 1 for row in rows):
        raise RunFailed("the client's output is not complete")
    return {row[0]: row[1:] for row in rows}


def runtime_version(runtime: str, info: dict) -> str:
    path = info["Runtimes"][runtime].get("path", runtime)
    shown = subprocess.run([path, "--version"], capture_output=True, text=True, check=False).stdout
    return shown.split("\n")[0] or f"{runtime}, unknown version"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("backend", nargs="+", choices=list(RUNTIMES))
    parser.add_argument("--hardware", required=True, help="the machine, its memory and its fixed clock speed")
    parser.add_argument("--core", type=int, help="run both containers on this core")
    parser.add_argument("--output", type=Path, default=REPO / "workspace" / "bench")
    args = parser.parse_args()
    if shutil.which("docker") is None:
        print("error: docker is not installed", file=sys.stderr)
        return 1

    failed = False
    try:
        info = json.loads(docker("info", "-f", "{{json .}}"))
        commit = git_commit()
        with image() as tag:
            for backend in args.backend:
                runtime = RUNTIMES[backend]
                if runtime not in info["Runtimes"]:
                    raise RunFailed(f"Docker has no runtime called {runtime} (evaluation/baselines/README.md)")
                samples = measure(tag, runtime, args.core)
                place = "any core" if args.core is None else f"core {args.core} only"
                failed = save({
                    "benchmark": "tool-call", "backend": backend, "date": date.today().isoformat(), "commit": commit,
                    "hardware": args.hardware,
                    "configuration": f"{runtime_version(runtime, info)}, {place}",
                    "environment": {"docker": info["ServerVersion"], "host_kernel": info["KernelVersion"],
                                    "architecture": platform.machine(), "hardening": " ".join(HARDENING)},
                    "cases": [{"parameters": {"message_bytes": size}, "samples": taken}
                              for size, taken in samples.items()],
                }, args.output, "" if args.core is None else "-one-core") != 0 or failed
    except (RunFailed, ProbeError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 1
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
