#!/usr/bin/env python3
"""Measure P2's tool call on the microVM baseline, with Firecracker.

    benchmarks/sandbox/run_microvm.py --firecracker FILE --kernel FILE \\
        --hardware "Raspberry Pi 4B 1 GB, 1.5 GHz fixed" [--core 0] [--output DIR]

A client and a tool that returns at once (baseline/tool_call.c) each run in a microVM of
their own, which holds a Linux kernel and that program alone. The two are joined by a
bridge. It is in a network namespace that this creates, so root is not needed, and the
host's network is not changed.

This needs Linux with /dev/kvm that the user can open, and unprivileged user namespaces.
README.md says where to get Firecracker and a kernel. Firecracker's own system call
filter is on. Its jailer, which needs root, is not used.

Give the same --hardware text as for seL4, or results.py does not compare them. Results
go to workspace/bench/ by default, as those of run_containers.py do.
"""

from __future__ import annotations

import argparse
import json
import os
import platform
import re
import subprocess
import sys
import tempfile
import time
from contextlib import contextmanager
from datetime import date
from pathlib import Path

from run_containers import PORT, RUNS, WARM_UP, build_program, git_commit, parse
from run_sel4 import REPO, RunFailed, save

TOOL, CLIENT = "10.0.0.2", "10.0.0.3"  # in the namespace only
MEMORY_MIB = 128
TIMEOUT = 60


def archive(program: bytes) -> bytes:
    """An initial file system (cpio, "newc" format) with one executable, /tool_call."""
    def entry(name: str, mode: int, data: bytes) -> bytes:
        fields = [0, mode, 0, 0, 1, 0, len(data), 0, 0, 0, 0, len(name) + 1, 0]
        header = b"070701" + b"".join(b"%08X" % f for f in fields) + name.encode() + b"\0"
        return pad(header) + pad(data)

    def pad(data: bytes) -> bytes:
        return data + b"\0" * (-len(data) % 4)

    return entry("tool_call", 0o100755, program) + entry("TRAILER!!!", 0, b"")


def machine(address: str, tap: str, kernel: Path, initrd: Path, arguments: str) -> dict:
    """Firecracker's configuration file. The program is the first process, and when it ends
    the kernel panics and the microVM stops."""
    boot = (f"console=ttyS0 reboot=k panic=1 pci=off loglevel=1 ip={address}:::255.255.255.0::eth0:off "
            f"rdinit=/tool_call -- {arguments}")
    return {
        "boot-source": {"kernel_image_path": str(kernel), "initrd_path": str(initrd), "boot_args": boot},
        "drives": [],
        "machine-config": {"vcpu_count": 1, "mem_size_mib": MEMORY_MIB},
        "network-interfaces": [{"iface_id": "eth0", "host_dev_name": tap,
                                "guest_mac": "06:00:0a:00:00:%02x" % int(address.rsplit(".", 1)[1])}],
    }


@contextmanager
def boot(name: str, config: dict, args: argparse.Namespace, directory: Path):
    """Start a microVM. Yields its process and the file with its console."""
    path, console = directory / f"{name}.json", directory / f"{name}.log"
    path.write_text(json.dumps(config), encoding="utf-8")
    command = [str(args.firecracker), "--no-api", "--config-file", str(path)]
    if args.core is not None:
        command = ["taskset", "--cpu-list", str(args.core), *command]
    with open(console, "wb") as output:
        process = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=output, stderr=subprocess.STDOUT)
    try:
        yield process, console
    finally:
        process.kill()
        process.wait()


def wait_for(what: str, console: Path, process: subprocess.Popen, done) -> str:
    deadline = time.monotonic() + TIMEOUT
    while True:
        ended = process.poll() is not None
        text = console.read_text(encoding="utf-8", errors="replace")
        if done(text):
            return text
        if ended or time.monotonic() > deadline:
            raise RunFailed(f"the {what} did not finish; the last of its console is {text[-500:]!r}")
        time.sleep(0.05)


def sample_lines(text: str) -> list[str]:
    """The client's output, without what the kernel and Firecracker print around it."""
    return [line.strip() for line in text.splitlines() if re.fullmatch(rf"\d+( \d+){{{RUNS}}}\s*", line)]


def inside(args: argparse.Namespace) -> None:
    """In the namespace, as its root: connect two microVMs, and print the client's samples."""
    for command in ("link add bench type bridge", "link set bench up",
                    "tuntap add tool mode tap", "link set tool master bench up",
                    "tuntap add client mode tap", "link set client master bench up"):
        subprocess.run(["ip", *command.split()], check=True)
    with tempfile.TemporaryDirectory(prefix="agentic-bench-") as name:
        directory = Path(name)
        initrd = directory / "initrd"
        initrd.write_bytes(archive(build_program(directory).read_bytes()))
        serve = machine(TOOL, "tool", args.kernel, initrd, f"serve {PORT}")
        call = machine(CLIENT, "client", args.kernel, initrd, f"call {TOOL} {PORT} {WARM_UP} {RUNS}")
        with boot("tool", serve, args, directory) as (tool, console):
            wait_for("tool", console, tool, lambda text: "ready" in text)
            with boot("client", call, args, directory) as (client, console):
                text = wait_for("client", console, client, lambda text: len(sample_lines(text)) == 2)
    print("\n".join(sample_lines(text)))


def measure(argv: list[str]) -> dict[int, list[int]]:
    """Run this program again in new user and network namespaces."""
    run = subprocess.run(["unshare", "--user", "--map-root-user", "--net", sys.executable, __file__, "--inside", *argv],
                         stdout=subprocess.PIPE, text=True, check=False)
    if run.returncode != 0:
        raise RunFailed("no result from the microVMs")
    return parse(run.stdout)


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--firecracker", type=Path, required=True, help="the Firecracker program")
    parser.add_argument("--kernel", type=Path, required=True, help="an uncompressed Linux kernel for the guests")
    parser.add_argument("--hardware", required=True, help="the machine, its memory and its fixed clock speed")
    parser.add_argument("--core", type=int, help="run both microVMs on this core")
    parser.add_argument("--output", type=Path, default=REPO / "workspace" / "bench")
    parser.add_argument("--inside", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args(argv)
    try:
        if args.inside:
            inside(args)
            return 0
        if not os.access("/dev/kvm", os.R_OK | os.W_OK):
            raise RunFailed("this user cannot open /dev/kvm")
        version = subprocess.run([args.firecracker, "--version"], capture_output=True, text=True,
                                 check=True).stdout.split("\n")[0]
        samples = measure(argv)
    except (RunFailed, OSError, subprocess.CalledProcessError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 1
    place = "any core" if args.core is None else f"core {args.core} only"
    return save({
        "benchmark": "tool-call", "backend": "microvm", "date": date.today().isoformat(), "commit": git_commit(),
        "hardware": args.hardware, "configuration": f"{version}, {place}",
        "environment": {"guest_kernel": args.kernel.name, "guest_memory_mib": MEMORY_MIB, "guest_processors": 1,
                        "host_kernel": platform.release(), "architecture": platform.machine()},
        "cases": [{"parameters": {"message_bytes": size}, "samples": taken} for size, taken in samples.items()],
    }, args.output, "" if args.core is None else "-one-core")


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
