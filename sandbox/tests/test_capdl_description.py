"""The description that the capDL specification comes from (sandbox/system/capdl/) gives each
domain what the kernel listed for the sandbox's own loader. Needs no seL4 sources."""

from __future__ import annotations

import struct
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "evaluation"), str(ROOT / "sandbox" / "system" / "capdl")]

import agent  # noqa: E402
import agent_tasks  # noqa: E402
import capabilities  # noqa: E402
import sandbox  # noqa: E402
import write_spec  # noqa: E402
from c_constants import Constants  # noqa: E402
from system import PAGE, READ, Cap, Interrupt, Object, Ports, Setup, System  # noqa: E402

KINDS = {"frame": 1, "endpoint": 4, "notification": 6, "vspace": 9, "cnode": 10, "thread": 12}
SUFFIXES = {"endpoint": "ep"}
FIRST_VECTOR = 16  # irq_user_min in the kernel, for x86-64


def listed(system: System) -> capabilities.Snapshot:
    """The description in the form in which capabilities.py reads the kernel's list."""
    names: dict[Object, str] = {}

    def name(target: Object) -> str:
        if isinstance(target, Interrupt):
            return f"{FIRST_VECTOR + target.vector:x}_irq"
        if isinstance(target, Ports):
            return f"{target.first:#x}{target.last:#x}_io_port"
        return names.setdefault(target, f"{len(names)}_{SUFFIXES.get(target.kind, target.kind)}")

    domains = []
    for _, described in sorted(zip(system.threads, system.domains), key=lambda pair: pair[0]):  # in the order of creation
        domain = capabilities.Domain(described.name, cspace=name(described.cspace))
        for slot, cap in described.cspace.slots.items():
            domain.caps[slot] = (name(cap.to), cap.rights + (f", badge: {cap.badge}" if cap.badge else ""))
        domain.pages = {vaddr: (name(cap.to), cap.rights) for vaddr, cap in described.pages.items()}
        domains.append(domain)
    return capabilities.Snapshot(domains, {slot: KINDS[cap.to.kind] for slot, cap in
                                           system.monitor.cspace.slots.items()})


class SandboxDescription(unittest.TestCase):
    def setUp(self) -> None:
        self.system = sandbox.describe("pc99", prints=True)

    def test_everyone_starts_with_what_is_recorded(self):
        recorded = (ROOT / "evaluation/results/capabilities/sandbox.txt").read_text(encoding="utf-8")
        snapshot = listed(self.system)
        self.assertEqual(capabilities.report("sandbox", snapshot), recorded)
        self.assertEqual(capabilities.problems(snapshot, {"supervisor"}), [])

    def test_only_who_prints_gets_the_serial_port(self):
        address = self.system.c.CONSOLE_VADDR
        self.assertFalse(any(address in d.pages for d in self.system.domains))
        without = sandbox.describe("pc99", prints=False)
        self.assertEqual([d.name for d in [*without.domains, without.monitor] if address in d.pages],
                         ["supervisor", "monitor"])

    def test_grant_slots_start_empty(self):
        first, count = self.system.grant_slots
        self.assertEqual(count, self.system.c.ENDPOINT_GRANTS)
        self.assertFalse(set(range(first, first + count)) & self.system.monitor.cspace.slots.keys())

    def test_no_domain_can_run_before_the_monitor(self):
        with self.assertRaises(ValueError):
            self.system.domain(0, "early", "agent", self.system.monitor.priority)

    def test_what_is_in_use_cannot_be_used_again(self):
        c, agent = self.system.c, self.system.domains[self.system.c.PD_AGENT]
        with self.assertRaises(ValueError):
            agent.cspace.put(c.SLOT_REPORTS, Cap(agent.cspace))
        with self.assertRaises(ValueError):
            agent.map(c.BUFFER_VADDR, Cap(Object("frame", "other"), READ))
        with self.assertRaises(ValueError):
            agent.map(c.SINK_VADDR + PAGE // 2, Cap(Object("frame", "other"), READ))


class AgentDescription(unittest.TestCase):
    def test_everyone_starts_with_what_is_recorded(self):
        recorded = (ROOT / "evaluation/results/capabilities/agent.txt").read_text(encoding="utf-8")
        snapshot = listed(agent.describe("pc99", prints=True))
        self.assertEqual(capabilities.report("agent", snapshot), recorded)
        self.assertEqual(capabilities.problems(snapshot, set()), [])

    def test_on_arm_the_devices_are_pages(self):
        system = agent.describe("bcm2711", prints=False)
        c, held = system.c, []
        for domain in system.domains:
            held += [(domain.name, cap.to.paddr) for cap in domain.pages.values() if cap.to.paddr]
            self.assertFalse(any(isinstance(cap.to, Ports) for cap in domain.cspace.slots.values()))
        self.assertEqual(held, [("supervisor", c.CONSOLE_PADDR), ("network", c.UART_PADDR),
                                ("clock", c.CLOCK_PADDR)])

    def test_the_setup_is_what_the_harness_writes(self):
        system = agent.describe("pc99", prints=True)
        magic, seconds, *rest = agent_tasks.SETUP.unpack(system.setup)
        self.assertEqual((magic, int(seconds.rstrip(b"\0"))),
                         (agent_tasks.MAGIC, agent_tasks.REQUEST_SECONDS))
        self.assertFalse(any(any(part) if isinstance(part, bytes) else part for part in rest))


class NobodyCanPassCapabilitiesOn(unittest.TestCase):
    def test_no_capability_has_the_grant_right(self):
        for image in (sandbox, agent):
            for platform in ("pc99", "bcm2711"):
                system = image.describe(platform, prints=True)
                caps = [cap for domain in (*system.domains, system.monitor)
                        for cap in domain.cspace.slots.values() if cap.to.kind == "endpoint"]
                self.assertGreater(len(caps), 20)
                self.assertFalse([cap for cap in caps if "G" in cap.rights])


class WhatTheMonitorIsTold(unittest.TestCase):
    def test_every_number_is_checked_by_the_compiler(self):
        system = sandbox.describe("pc99", prints=True)
        text = write_spec.tables(system, dict.fromkeys(sandbox.PROGRAMS, 0x401000))
        self.assertIn('_Static_assert(BADGE_FAULT(1) == 4ul, "BADGE_FAULT(1)");', text)
        self.assertEqual(text.count("_Static_assert("), len(system.c.used))
        self.assertIn(".flags = 0x0,", text)
        self.assertIn(".held = 163,", text)
        self.assertEqual(text.count(", 0x401000},"), len(system.domains))


class FirstStackPage(unittest.TestCase):
    TOP = 0x20000

    def words(self, page: bytes, pointer: int, count: int) -> tuple[int, ...]:
        return struct.unpack_from(f"<{count}Q", page, pointer - (self.TOP - PAGE))

    def test_a_program_finds_its_arguments(self):
        page, pointer, parts = write_spec.first_stack_page(self.TOP, [256, 0], [32, 0x400000])
        self.assertEqual(parts, {})
        self.assertEqual((len(page), pointer % 16), (PAGE, 0))
        count, first, second, *rest = self.words(page, pointer, 9)
        self.assertEqual((count, rest), (2, [0, 0, 32, 0x400000, 0, 0]))
        at = self.TOP - PAGE
        self.assertEqual((page[first - at:first - at + 4], page[second - at:]), (b"256\0", b"0\0"))

    def test_an_argument_from_the_setup_gets_room(self):
        page, pointer, parts = write_spec.first_stack_page(self.TOP, [7, Setup(16, 8), 9], [])
        _, _, second, third = self.words(page, pointer, 4)
        at = self.TOP - PAGE
        self.assertEqual(parts, {second - at: Setup(16, 8)})
        self.assertEqual((third - second, page[third - at:]), (8, b"9\0"))

    def test_a_program_finds_its_headers(self):
        headers = bytes(range(112))
        page, pointer, _ = write_spec.first_stack_page(self.TOP, [7], [32, 0x400000], headers)
        _, _, _, _, *vector = self.words(page, pointer, 14)
        found = dict(zip(vector[::2], vector[1::2]))
        self.assertEqual((found[32], found[write_spec.AT_PHENT], found[write_spec.AT_PHNUM]), (0x400000, 56, 2))
        at = found[write_spec.AT_PHDR] - (self.TOP - PAGE)
        self.assertEqual((page[at:at + 112], page[-2:]), (headers, b"7\0"))

    def test_the_headers_of_a_real_program(self):
        headers = write_spec.program_headers(Path(sys.executable).read_bytes())
        kinds = [struct.unpack_from("<I", headers, at)[0] for at in range(0, len(headers), 56)]
        self.assertIn(1, kinds)  # PT_LOAD
        with self.assertRaises(ValueError):
            write_spec.program_headers(bytes(64))

    def test_too_many_arguments_are_refused(self):
        with self.assertRaises(ValueError):
            write_spec.first_stack_page(self.TOP, [1] * 500, [])


class ReadingHeaders(unittest.TestCase):
    def read(self, text: str) -> Constants:
        with tempfile.TemporaryDirectory() as directory:
            header = Path(directory) / "a.h"
            header.write_text(text, encoding="utf-8")
            return Constants([header], {"KNOWN": 7})

    def test_reads_what_the_headers_use(self):
        c = self.read("enum { A, B = 4, /* no */ C, D = C + 2 };\n#define E (KNOWN - 1) /* yes */\n"
                      "#define F(n) ((unsigned long)(n) << B)\n#define G 0x10ul\n#define H F(G)\n")
        self.assertEqual([c.A, c.B, c.C, c.D, c.E, c.F(3), c.G, c.H], [0, 4, 5, 7, 6, 48, 16, 256])
        self.assertEqual(c.used["F(3)"], 48)
        self.assertNotIn("F(16)", c.used)  # only what was asked for

    def test_an_unknown_name_is_an_error(self):
        with self.assertRaises(AttributeError):
            self.read("#define A 1\n").B


if __name__ == "__main__":
    unittest.main()
