#!/usr/bin/env python3
"""Lists who holds what in the seL4 images, as the kernel sees it.

``make sandbox-capabilities`` builds the sandbox image and the agent image so that
they stop just before the monitor takes its first request, and print the kernel's own
list of capabilities and page tables (``sandbox/system/src/snapshot.c``). This script
turns each list into a text that can be reviewed and compared, in
``evaluation/results/capabilities/``.

It fails if a list breaks one of the rules in :func:`problems`, whatever the recorded
text says, or if the text differs from the recorded one. ``--record`` replaces the
recorded texts, unless a rule is broken. It also fails if seL4's integrity theorem could
have no policy for one of the untrusted domains (``integrity.py``).

What the lists do not show:

* pages that the monitor can grant, because no domain has them yet;
* the monitor's own page tables, which the kernel leaves out of its list;
* the rights of the monitor's endpoint capabilities and of those that start-up leaves
  behind, except when one has every right, which is refused;
* a notification that is bound to a thread.

On AArch64 (``SEL4_PLAT=bcm2711``) the images have a kernel whose listing code is corrected
(``sandbox/system/kernel-list.patch``), because the list of the pinned one stops at an
assertion and leaves pages out. The recorded texts for it end in ``-bcm2711.txt``.
"""

from __future__ import annotations

import argparse
import difflib
import importlib
import re
import subprocess
import sys
import tempfile
import time
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from pathlib import Path

EVAL_DIR = Path(__file__).resolve().parent
if str(EVAL_DIR) not in sys.path:
    sys.path.insert(0, str(EVAL_DIR))

from integrity import authority, broken_rules  # noqa: E402
from sel4_qemu import PLATFORM, images, qemu_command  # noqa: E402

RESULTS = EVAL_DIR / "results" / "capabilities"
TIMEOUT = 60.0
ENDS = ("snapshot: end\n", "snapshot: end of leftovers\n")

# Domains that hold the CNodes of others in an image that is for tests only
# (sandbox/system/include/agentic/inspect.h).
IMAGES = {"sandbox": {"supervisor"}, "agent": set()}
SUPERVISOR = "supervisor"
DRIVERS = {"network", "clock", "random"}  # the only domains with a device

# The kernel's numbers for the kinds of capability that the monitor may hold
# (cap_tag in structures_gen.h, the same for x86-64 and AArch64).
KINDS = {1: "page", 4: "endpoint", 6: "notification", 9: "address space", 10: "CNode", 12: "thread"}
OWN_THREAD, OWN_CNODE = 1, 2
DOMAIN_CONTROL = 20

# Where the loader puts what it shares (sandbox/system/include/agentic/system.h). Below
# it are a program's own code, data and stack.
WINDOW = 0x60000000
# Physical addresses of device registers: everything from here to 4 GB on the Raspberry Pi 4,
# and no memory on the pc99 machine either. Memory of a larger board lies above it too.
DEVICES = range(0xfc000000, 1 << 32)
KERNEL_HALF = 1 << 47  # no program can use these addresses

RIGHTS = {"R": "receive", "W": "send", "G": "grant", "P": "reply"}


class SnapshotError(Exception):
    pass


@dataclass
class Domain:
    name: str
    caps: dict[int, tuple[str, str]] = field(default_factory=dict)  # slot: object, attributes
    pages: dict[int, tuple[str, str]] = field(default_factory=dict)  # address: frame, rights
    cspace: str = ""
    tables: set[str] = field(default_factory=set)  # its page tables


@dataclass
class Snapshot:
    domains: list[Domain]
    monitor: dict[int, int]  # slot: kind
    # What start-up left where no thread can reach it. seL4's integrity theorem counts that.
    left: dict[int, int] = field(default_factory=dict)  # kind: how many
    every_right: list[str] = field(default_factory=list)  # endpoints, held or left behind


# ----------------------------------------------------------------------------
# Reading the kernel's list
# ----------------------------------------------------------------------------

def _blocks(text: str) -> dict[str, list[tuple[str, str]]]:
    """The `name { key: value ... }` blocks of the `caps` part. The kernel's own tables
    are in every address space, so they come up again and again."""
    blocks: dict[str, list[tuple[str, str]]] = {}
    current: list[tuple[str, str]] | None = None
    for line in text.splitlines():
        if line == "}":
            current = None
        elif line.endswith(" {"):
            name = line[:-2]
            current = blocks[name] = []
        elif current is not None:
            key, separator, value = line.partition(": ")
            if not separator:
                raise SnapshotError(f"cannot read {line!r}")
            current.append((key, value))
    return blocks


def _pages(blocks: dict, frames: dict[str, str], table: str, shifts: list[int], base: int,
           tables: set[str]) -> dict:
    """The pages below a table, by address. Adds the table and those below it to `tables`."""
    pages = {}
    tables.add(table)
    for key, value in blocks.get(table, []):
        address = base + (int(key, 16) << shifts[0])
        if address >= KERNEL_HALF:
            continue
        name, _, attributes = value.partition(" ")
        if name.startswith("frame_"):
            pages[address] = (frames[name], attributes.strip("()").split(",")[0])
        elif len(shifts) > 1 and name in blocks:
            pages.update(_pages(blocks, frames, name, shifts[1:], address, tables))
        else:
            raise SnapshotError(f"{name} is not listed")
    return pages


def parse(text: str, names: list[str]) -> Snapshot:
    """`names` are the domains in the order in which their threads were created."""
    text = re.sub(r"\x1b\[[0-9;]*m|\r", "", text)
    if not all(end in text for end in ENDS):
        raise SnapshotError("the list is not complete")
    monitor = {int(slot, 16): int(kind) for slot, kind in
               re.findall(r"^snapshot: monitor slot (0x[0-9a-f]+) kind (\d+)$", text, re.M)}
    listed = re.search(r"^objects \{\n(.*?)^\}\ncaps \{\n(.*?)^\}\nirq maps", text, re.M | re.S)
    if listed is None:
        raise SnapshotError("the kernel printed no list")
    objects, caps = listed[1], listed[2]
    # On AArch64 the kernel writes 0x twice.
    frames = {frame: f"0x{address}" for frame, address in re.findall(
        r"^(frame_\S+) = frame \(\w+, paddr: (?:0x)+([0-9a-f]+)\)$", objects, re.M)}
    blocks = _blocks(caps)
    threads = [name for name in blocks if name.endswith("_tcb")]
    if len(threads) != len(names):
        raise SnapshotError(f"{len(threads)} threads are listed for {len(names)} domains")

    domains = []
    for name, thread in zip(names, reversed(threads)):  # the kernel lists the newest first
        slots = dict(blocks[thread])
        domain = Domain(name, cspace=slots["cspace"].split(" ")[0])
        vspace = slots["vspace"].split(" ")[0]
        if domain.cspace not in blocks or vspace not in blocks:
            raise SnapshotError(f"the CSpace or address space of {name} is not listed")
        for slot, value in blocks[domain.cspace]:
            target, _, attributes = value.partition(" ")
            domain.caps[int(slot, 16)] = (target, attributes.strip("()"))
        domain.pages = _pages(blocks, frames, vspace, [39, 30, 21, 12], 0, domain.tables)
        domains.append(domain)
    left = {int(kind): int(count) for count, kind in
            re.findall(r"^snapshot: left (\d+) of kind (\d+)$", text, re.M)}
    every_right = re.findall(r"^snapshot: every right (\w+ in slot 0x[0-9a-f]+)$", text, re.M)
    return Snapshot(domains, monitor, left, every_right)


# ----------------------------------------------------------------------------
# What must hold for every image
# ----------------------------------------------------------------------------

def _kind(target: str) -> str:
    return target.rsplit("_", 1)[-1] if "_" in target else target


def _device(frame: str) -> bool:
    return frame.startswith("0x") and int(frame, 16) in DEVICES


def _receivers(snapshot: Snapshot) -> dict[str, list[str]]:
    receivers: dict[str, list[str]] = defaultdict(list)
    for domain in snapshot.domains:
        for target, attributes in domain.caps.values():
            if _kind(target) in ("ep", "notification") and "R" in attributes.split(",")[0]:
                receivers[target].append(domain.name)
    return receivers


def problems(snapshot: Snapshot, may_inspect: set[str]) -> list[str]:
    found = []
    cspaces = {d.cspace: d.name for d in snapshot.domains}
    receivers = _receivers(snapshot)
    owners: dict[str, set[str]] = defaultdict(set)
    for domain in snapshot.domains:
        for slot, (target, attributes) in sorted(domain.caps.items()):
            kind, where = _kind(target), f"{domain.name}, slot {slot}"
            owners[target].add(domain.name)
            if kind in ("ep", "notification"):
                if "G" in attributes.split(",")[0]:
                    found.append(f"{where}: it can pass capabilities on")
                if kind == "ep" and target not in receivers and domain.name != SUPERVISOR:
                    found.append(f"{where}: it can send requests to the monitor")
            elif kind == "cnode":
                if target in cspaces and domain.name not in may_inspect:
                    found.append(f"{where}: it controls the CSpace of {cspaces[target]}")
            elif kind in ("irq", "port"):
                if domain.name not in DRIVERS:
                    found.append(f"{where}: it controls a device")
            else:
                found.append(f"{where}: it holds a capability of kind {kind}")
    for target, holders in owners.items():
        if _kind(target) == "cnode" and target not in cspaces and len(holders) > 1:
            found.append(f"{' and '.join(sorted(holders))} share a CNode")

    users: dict[str, set[str]] = defaultdict(set)
    for domain in snapshot.domains:
        for address, (frame, _) in domain.pages.items():
            if address < WINDOW:
                users[frame].add(domain.name)
            if _device(frame) and domain.name not in DRIVERS:
                found.append(f"{domain.name}, address {address:#x}: it controls a device")
    for domain in snapshot.domains:
        for address, (frame, _) in domain.pages.items():
            others = users[frame] - {domain.name}
            if others:
                found.append(f"{domain.name}, address {address:#x}: a page of {sorted(others)[0]}")

    kinds = Counter(snapshot.monitor.values())
    found += [f"the monitor holds {n} capabilities of kind {kind}"
              for kind, n in sorted(kinds.items()) if kind not in KINDS]
    found += [f"an endpoint capability with every right is {where}" for where in snapshot.every_right]
    if DOMAIN_CONTROL in snapshot.left:
        found.append("start-up left the control of the scheduler's domains behind")
    if snapshot.monitor.get(OWN_THREAD) != 12 or snapshot.monitor.get(OWN_CNODE) != 10:
        found.append("the monitor does not hold its own thread and CNode where it looks for them")
    return found


# ----------------------------------------------------------------------------
# The text
# ----------------------------------------------------------------------------

def _list(names: list[str]) -> str:
    return ", ".join(dict.fromkeys(names))


def _describe(target: str, attributes: str, domain: Domain, snapshot: Snapshot,
              receivers: dict[str, list[str]]) -> str:
    kind = _kind(target)
    if kind in ("ep", "notification"):
        rights, _, badge = attributes.partition(", badge: ")
        to = _list(receivers[target]) if target in receivers else (
            "the monitor" if kind == "ep" else "no domain that is listed")
        what = "endpoint" if kind == "ep" else "notification"
        may = ", ".join(RIGHTS[r] for r in rights) or "no rights"
        return f"{what} received by {to}: {may}" + (f", badge {badge}" if badge else "")
    if kind == "cnode":
        owner = next((d.name for d in snapshot.domains if d.cspace == target), None)
        return f"CNode of {owner}" if owner else "a CNode of its own, for replies"
    if kind == "irq":
        return "interrupt " + str(int(target.split("_")[0], 16))
    if kind == "port":
        first, last = re.fullmatch(r"0x([0-9a-f]+)0x([0-9a-f]+)_io_port", target).groups()
        return f"I/O ports {int(first, 16):#x} to {int(last, 16):#x}"
    return f"{target} {attributes}".strip()


def report(image: str, snapshot: Snapshot) -> str:
    receivers = _receivers(snapshot)
    lines = [f"Capabilities in the {image} image when the monitor takes its first request.",
             "Written by evaluation/capabilities.py, which explains what is left out.", "",
             "monitor"]
    kinds = Counter(KINDS.get(k, f"kind {k}") for k in snapshot.monitor.values())
    lines += [f"  {n} x {kind}" for kind, n in sorted(kinds.items())]
    for domain in snapshot.domains:
        lines += ["", domain.name]
        for slot, (target, attributes) in sorted(domain.caps.items()):
            lines.append(f"  slot {slot}: {_describe(target, attributes, domain, snapshot, receivers)}")
        for address, (frame, rights) in sorted(domain.pages.items()):
            if address < WINDOW:
                continue
            shared = [f"{d.name} ({r.replace('X', '')})" for d in snapshot.domains
                      for f, r in d.pages.values() if f == frame and d is not domain]
            lines.append(f"  page {address:#x}: {rights.replace('X', '')}"
                         + (f", device registers at {frame}" if _device(frame) else "")
                         + (f", shared with {_list(shared)}" if shared else ""))
    return "\n".join(lines) + "\n"


# ----------------------------------------------------------------------------
# Running an image
# ----------------------------------------------------------------------------

def names_in_specification(specification: str, domains: list[str]) -> list[str]:
    """The domains in the order in which the capDL loader creates their threads."""
    known = {re.sub(r"\W", "_", name): name for name in domains}
    threads = re.findall(r'^\.name = "domain_(\w+)_tcb",$', specification, re.M)
    if sorted(threads) != sorted(known):
        raise SnapshotError(f"the specification has the threads {', '.join(threads)}")
    return [known[thread] for thread in threads]


def recorded_path(image: str, platform: str) -> Path:
    return RESULTS / (f"{image}.txt" if platform == "pc99" else f"{image}-{platform}.txt")


def take_snapshot(image: str) -> Snapshot:
    """The list of an image, with its domains in the order of its description."""
    system = importlib.import_module(image).describe(PLATFORM, prints=True)
    order = [domain.name for domain in system.domains]
    specification = images(f"snapshot-{image}").parent / "spec.c"
    snapshot = parse(boot(image), names_in_specification(specification.read_text(encoding="utf-8"), order))
    snapshot.domains.sort(key=lambda domain: order.index(domain.name))
    return snapshot


def boot(image: str) -> str:
    with tempfile.TemporaryDirectory(prefix="capabilities-") as directory:
        console = Path(directory) / "console"
        console.touch()
        process = subprocess.Popen(qemu_command(images(f"snapshot-{image}"), console),
                                   stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)
        try:
            deadline = time.monotonic() + TIMEOUT
            text = ""
            while not all(end in text.replace("\r", "") for end in ENDS):
                if time.monotonic() > deadline or process.poll() is not None:
                    raise SnapshotError(f"no complete list from the {image} image; it ends "
                                        f"{text[-300:]!r}")
                time.sleep(0.2)
                text = console.read_text(encoding="utf-8", errors="replace")
            return text
        finally:
            process.kill()
            process.wait()


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--record", action="store_true", help="replace the recorded lists")
    args = parser.parse_args(argv)
    failed = False
    for image, may_inspect in IMAGES.items():
        try:
            snapshot = take_snapshot(image)
        except SnapshotError as error:
            print(f"FAIL {image}: {error}")
            failed = True
            continue
        found = problems(snapshot, may_inspect)
        held = authority(snapshot)
        untrusted = [domain.name for domain in snapshot.domains if domain.name != SUPERVISOR]
        found += [f"no integrity policy for {name}: {broken}"
                  for name in untrusted for broken in broken_rules(held, name)]
        for problem in found:
            print(f"FAIL {image}: {problem}")
        text, path = report(image, snapshot), recorded_path(image, PLATFORM)
        if args.record and not found:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
        recorded = path.read_text(encoding="utf-8") if path.exists() else ""
        difference = list(difflib.unified_diff(recorded.splitlines(), text.splitlines(),
                                               "recorded", "this image", lineterm=""))
        print("\n".join(difference))
        failed = failed or bool(found or difference)
        if not found and not difference:
            print(f"ok   {image}: {len(snapshot.domains)} domains and the monitor hold what is recorded, "
                  f"and seL4's integrity theorem has a policy for {len(untrusted)} untrusted ones")
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
