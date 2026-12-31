#!/usr/bin/env python3
"""Run the seL4 benchmark images and save what they measure (P1, and P2's tool call).

    SEL4_PLAT=bcm2711 make sandbox-bench       # build both, and a dry run of each in QEMU
    benchmarks/sandbox/run_sel4.py revoke --serial /dev/ttyUSB0 \\
        --hardware "Raspberry Pi 4B 1 GB, 1.5 GHz fixed" [--reset-command CMD]
    benchmarks/sandbox/run_sel4.py revoke --log FILE --hardware "..."

With --serial, a Raspberry Pi 4 runs the image. Loading it is up to the board's boot
loader. The command, if given, restarts the board once this is listening. With --log,
a terminal program has saved the output of such a run in a file. Results go to
benchmarks/results/, and need review before they are committed.

QEMU does not model the time that anything takes. A dry run shows that the image, its
own checks and this program work, and its files go to workspace/bench/, marked with a
backend that results.py refuses to report.

The image prints the lines that sel4/bench.h describes.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import select
import subprocess
import sys
import termios
from collections.abc import Iterator
from contextlib import contextmanager
from datetime import date
from pathlib import Path
from typing import NamedTuple

import results

REPO = Path(__file__).resolve().parent.parent.parent
IMAGE = "images/capdl-loader-image-arm-bcm2711"
BENCHMARKS = ("revoke", "tool-call")
CLOCK_TOLERANCE = 0.02
SPEED = termios.B115200


class RunFailed(Exception):
    """There is no result."""


class Output(NamedTuple):
    hertz: float  # of the cycle counter
    cases: list[tuple[int, int, list[int]]]  # two parameters, samples in cycles


def build_dir(name: str) -> Path:
    return REPO / "workspace" / f"sandbox-bench-{name}-bcm2711-verified_build"


# -- What the image prints ---------------------------------------------------


def clock_rate(numbers: list[int]) -> float:
    """The counter's frequency. It has to be the same in user mode and in the kernel."""
    hertz, user_cycles, user_ticks, kernel_cycles, kernel_ticks = numbers
    if 0 in numbers:
        raise RunFailed(f"the cycle counter or the timer stands still: {numbers}")
    user = user_cycles * hertz / user_ticks
    kernel = kernel_cycles * hertz / kernel_ticks
    if abs(user - kernel) > CLOCK_TOLERANCE * user:
        raise RunFailed(f"the cycle counter runs at {user:.4g} Hz in user mode and {kernel:.4g} Hz in the "
                        "kernel, so it does not count all of the kernel's work, or the clock speed changes")
    return kernel


def numbers_in(line: str, count: int, base: int = 10) -> list[int]:
    try:
        numbers = [int(n, base) for n in line.split()]
    except ValueError:
        numbers = []
    if len(numbers) != count:
        raise RunFailed(f"expected {count} numbers from the image, got {line!r}")
    return numbers


def parse(name: str, lines: Iterator[str]) -> Output:
    """Read one run. Whatever comes before its first line is from the boot loader."""
    if not any(line == f"bench {name}" for line in lines):
        raise RunFailed("the output ended before the benchmark started")
    hertz, cases = 0.0, []
    for line in lines:
        word, _, rest = line.partition(" ")
        if word == "clock":
            hertz = clock_rate(numbers_in(rest, 5))
        elif word == "case":
            first, second, count, total = numbers_in(rest, 4)
            samples: list[int] = []
            while len(samples) < count:
                text = next(lines, "")
                samples += numbers_in(text, min(10, count - len(samples)), 16)
            if sum(samples) != total:
                raise RunFailed(f"the samples of case {first} {second} were damaged on the way")
            cases.append((first, second, samples))
        elif word == "done":
            if not hertz or not cases:
                raise RunFailed("the image finished without a result")
            return Output(hertz, cases)
        elif word == "failed":
            raise RunFailed(f"a check in the image failed: {rest}")
        else:
            raise RunFailed(f"unexpected line from the image: {line!r}")
    raise RunFailed("the output ended early")


# -- Where it runs -----------------------------------------------------------


def lines_from(fd: int, timeout: float) -> Iterator[str]:
    """Lines until the other end closes. `timeout` is the longest silence."""
    data = b""
    while True:
        *lines, data = data.split(b"\n")
        for line in lines:
            yield line.decode("ascii", "replace").strip()
        if not select.select([fd], [], [], timeout)[0]:
            raise RunFailed(f"nothing from the image for {timeout:g} s. A benchmark kernel prints nothing "
                            "when it stops, so look for the fault with the sandbox image")
        try:
            chunk = os.read(fd, 65536)
        except OSError as e:
            raise RunFailed(f"cannot read from the serial port: {e}") from e
        if not chunk:
            return
        data += chunk


@contextmanager
def qemu(image: Path) -> Iterator[int]:
    # The second port is the console, as in sandbox/system/simulate_bcm2711.py.
    command = ["qemu-system-aarch64", "-machine", "raspi4b", "-global", "arm_gic.has-security-extensions=on",
               "-m", "2G", "-display", "none", "-monitor", "none", "-no-reboot", "-serial", "null",
               "-serial", "stdio", "-kernel", str(image)]
    try:
        process = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE)
    except FileNotFoundError as e:
        raise RunFailed("QEMU is not installed; use `make sandbox-bench`") from e
    try:
        yield process.stdout.fileno()
    finally:
        process.kill()
        process.wait()
        process.stdout.close()


@contextmanager
def serial_port(device: str, reset_command: str | None) -> Iterator[int]:
    try:
        fd = os.open(device, os.O_RDWR | os.O_NOCTTY)
    except OSError as e:
        raise RunFailed(f"cannot open {device}: {e}") from e
    try:
        # Raw, 8 bits, no parity, no flow control.
        control = termios.tcgetattr(fd)[6]
        control[termios.VMIN], control[termios.VTIME] = 1, 0
        termios.tcsetattr(fd, termios.TCSANOW,
                          [0, 0, termios.CS8 | termios.CREAD | termios.CLOCAL, 0, SPEED, SPEED, control])
        termios.tcflush(fd, termios.TCIFLUSH)
        if reset_command:
            subprocess.run(reset_command, shell=True, check=True)
        yield fd
    except subprocess.CalledProcessError as e:
        raise RunFailed(f"the reset command failed: {e}") from e
    finally:
        os.close(fd)


@contextmanager
def saved_output(log: Path) -> Iterator[int]:
    try:
        with log.open("rb") as f:
            yield f.fileno()
    except OSError as e:
        raise RunFailed(f"cannot read {log}: {e}") from e


# -- Results -----------------------------------------------------------------


def describe_build(build: Path) -> tuple[str, str]:
    """The image's commit, and how its kernel and monitor differ from the reference design."""
    try:
        commit = (build / "commit").read_text(encoding="ascii").strip()
        limits = (build / "limits" / "limits.txt").read_text(encoding="ascii").split()
        config = (build / "kernel" / "gen_config" / "kernel" / "gen_config.h").read_text(encoding="utf-8")
    except OSError as e:
        raise RunFailed(f"the image is not built; use `make sandbox-bench` ({e})") from e
    options = set(re.findall(r"^#define\s+CONFIG_(\w+)\s+1\b", config, re.M))
    if "VERIFICATION_BUILD" not in options or options & {"DEBUG_BUILD", "PRINTING"}:
        raise RunFailed("the image has a debug kernel, which must not be measured")
    extra = [name for name in ("EXPORT_PMU_USER", "EXPORT_VCNT_USER") if name in options]
    return commit, (f"seL4 with the settings of AARCH64_bcm2711_verified.cmake "
                    f"and {', '.join(extra)}; "
                    f"monitor limits: {', '.join(limits) or 'the normal ones'}")


def as_result(name: str, output: Output, about: dict) -> dict:
    """The format that results.py describes."""
    cases = []
    for first, second, cycles in output.cases:
        if name == "revoke":
            cases.append({"parameters": {"other_grants": first, "shared_state": bool(second)}, "samples": cycles})
        else:
            cases.append({"parameters": {"message_bytes": first},
                          "samples": [round(c * 1e9 / output.hertz, 1) for c in cycles]})
    return {"benchmark": name, **about, "clock_hz": round(output.hertz), "cases": cases}


def save(run: dict, directory: Path, suffix: str = "") -> int:
    """Write the file even if it is not valid, since a run on the board takes effort."""
    directory.mkdir(parents=True, exist_ok=True)
    path = directory / f"{run['date']}-{run['benchmark']}-{run['backend']}{suffix}.json"
    path.write_text(json.dumps(run) + "\n", encoding="utf-8")
    print(f"wrote {path}")
    return results.main([*(["--dry-run"] if run["backend"] == results.DRY_RUN else []), str(path)])


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("benchmark", nargs="*", metavar="benchmark",
                        help=f"{' or '.join(BENCHMARKS)} (default: both)")
    parser.add_argument("--serial", metavar="DEVICE", help="the board's serial port; default: run in QEMU")
    parser.add_argument("--log", type=Path, metavar="FILE", help="output of the board that was saved before")
    parser.add_argument("--hardware", help="with --serial or --log: the board, its memory and its fixed clock speed")
    parser.add_argument("--reset-command", help="with --serial: a shell command that restarts the board")
    parser.add_argument("--timeout", type=float, default=60, help="longest silence in seconds (default: 60)")
    parser.add_argument("--output", type=Path, help="directory for the results")
    args = parser.parse_args()
    names = args.benchmark or list(BENCHMARKS)
    if unknown := set(names) - set(BENCHMARKS):
        parser.error(f"unknown benchmark: {', '.join(sorted(unknown))}")
    board = bool(args.serial or args.log)
    if args.serial and args.log:
        parser.error("use only one of --serial and --log")
    if board and (len(names) != 1 or not args.hardware):
        parser.error("--serial and --log need one benchmark, the one that the board boots, and --hardware")
    if not board and args.hardware or not args.serial and args.reset_command:
        parser.error("--hardware is for --serial and --log, and --reset-command for --serial")

    failed = False
    for name in names:
        try:
            commit, configuration = describe_build(build_dir(name))
            about = {"backend": "sel4-hw" if board else results.DRY_RUN, "date": date.today().isoformat(),
                     "commit": commit, "hardware": args.hardware or "QEMU raspi4b", "configuration": configuration}
            source = (serial_port(args.serial, args.reset_command) if args.serial
                      else saved_output(args.log) if args.log
                      else qemu(build_dir(name) / IMAGE))
            with source as fd:
                output = parse(name, lines_from(fd, args.timeout))
        except RunFailed as e:
            print(f"error: {name}: {e}", file=sys.stderr)
            failed = True
            continue
        directory = args.output or (results.RESULTS if board else REPO / "workspace" / "bench")
        failed = save(as_result(name, output, about), directory) != 0 or failed
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
