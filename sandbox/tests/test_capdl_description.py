"""The description that the capDL specification comes from (sandbox/system/capdl/) gives each
domain what the kernel lists. Needs no seL4 sources."""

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
import benchmark  # noqa: E402
import capabilities  # noqa: E402
import sandbox  # noqa: E402
import servers  # noqa: E402
import scenario  # noqa: E402
import write_spec  # noqa: E402
from c_constants import Constants  # noqa: E402
from system import CALL, PAGE, READ, RECEIVE, WORD_BITS, Cap, Interrupt, Object, Ports, Setup, System  # noqa: E402

KINDS = {"frame": 1, "endpoint": 4, "notification": 6, "vspace": 9, "cnode": 10, "thread": 12}
SUFFIXES = {"endpoint": "ep"}
FIRST_VECTOR = 16  # irq_user_min in the kernel, for x86-64


def listed(system: System) -> capabilities.Snapshot:
    """The description in the form in which capabilities.py reads the kernel's list."""
    names: dict[Object, str] = {}

    def name(target: Object) -> str:
        if isinstance(target, Interrupt):
            return f"{target.line if system.arm else FIRST_VECTOR + target.vector:x}_irq"
        if isinstance(target, Ports):
            return f"{target.first:#x}{target.last:#x}_io_port"
        if target.kind == "frame" and target.paddr:
            return f"{target.paddr:#x}"
        return names.setdefault(target, f"{len(names)}_{SUFFIXES.get(target.kind, target.kind)}")

    domains = []
    for described in system.domains:
        domain = capabilities.Domain(described.name, cspace=name(described.cspace))
        for slot, cap in described.cspace.slots.items():
            domain.caps[slot] = (name(cap.to), cap.rights + (f", badge: {cap.badge}" if cap.badge else ""))
        domain.pages = {vaddr: (name(cap.to), cap.rights) for vaddr, cap in described.pages.items()}
        domains.append(domain)
    return capabilities.Snapshot(domains, {slot: KINDS[cap.to.kind] for slot, cap in
                                           system.monitor.cspace.slots.items()})


def check_records(test: unittest.TestCase, image: str, describe) -> None:
    for platform in ("pc99", "bcm2711"):
        with test.subTest(platform):
            snapshot = listed(describe(platform, prints=True))
            recorded = capabilities.recorded_path(image, platform).read_text(encoding="utf-8")
            test.assertEqual(capabilities.report(image, snapshot), recorded)
            test.assertEqual(capabilities.problems(snapshot, capabilities.IMAGES[image]), [])


class SandboxDescription(unittest.TestCase):
    def setUp(self) -> None:
        self.system = sandbox.describe("pc99", prints=True)

    def test_everyone_starts_with_what_is_recorded(self):
        check_records(self, "sandbox", sandbox.describe)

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
        check_records(self, "agent", agent.describe)

    def test_each_task_has_an_agent_and_stores_of_its_own(self):
        """The monitor can map a page only where it has a window for it. So whatever the supervisor
        asks for, no agent reaches the store of another task."""
        system = agent.describe("pc99", prints=True)
        c, agents = system.c, agent.agents(system.c)
        reach: dict[int, set[int]] = {}
        frames: dict[Object, set[int]] = {}
        for window in system.windows:
            reach.setdefault(window.object, set()).add(window.domain)
            frames.setdefault(system.monitor.cspace.slots[window.frame].to, set()).add(window.object)
        self.assertEqual({len(objects) for objects in frames.values()}, {1})
        self.assertEqual((len(set(agents)), agents[-1] + 1), (c.TASK_COUNT, len(system.domains)))
        for task, own in enumerate(agents):
            supervisor = c.TASK_PD_SUPERVISOR
            self.assertEqual(reach[c.TASK_STORE_OF(c.TASK_WORKSPACE, task)], {supervisor, own})
            self.assertEqual(reach[c.TASK_STORE_OF(c.TASK_BRIEF, task)], {supervisor, own})
            self.assertEqual(reach[c.TASK_STORE_OF(c.TASK_VAULT, task)], {own})
        self.assertEqual(reach[c.TASK_OUTBOX], {c.TASK_PD_SUPERVISOR, agents[0]})
        stores = {n for n, o in enumerate(system.objects) if o.kind == "AGENTIC_KIND_STORE"}
        self.assertEqual(stores, {c.TASK_OUTBOX, *range(c.TASK_WORKSPACE, c.TASK_OBJECT_COUNT)})

    def test_agents_share_no_page_and_no_endpoint_to_receive_on(self):
        system = agent.describe("pc99", prints=True)
        own = [system.domains[pd] for pd in agent.agents(system.c)]
        for one in own:
            for other in own:
                if one is other:
                    continue
                self.assertFalse({cap.to for cap in one.pages.values()} & {cap.to for cap in other.pages.values()})
                both = {cap.to for cap in one.cspace.slots.values()} & {cap.to for cap in other.cspace.slots.values()}
                # They can all send to the supervisor, and only the supervisor receives there.
                self.assertEqual({thing.name for thing in both}, {"reports"})
                self.assertFalse([cap for cap in one.cspace.slots.values() if cap.to in both and "R" in cap.rights])

    def test_on_arm_the_devices_are_pages(self):
        system = agent.describe("bcm2711", prints=False)
        c, held = system.c, []
        for domain in system.domains:
            held += [(domain.name, cap.to.paddr) for cap in domain.pages.values() if cap.to.paddr]
            self.assertFalse(any(isinstance(cap.to, Ports) for cap in domain.cspace.slots.values()))
        self.assertEqual(held, [("supervisor", c.CONSOLE_PADDR), ("network", c.UART_PADDR),
                                ("clock", c.CLOCK_PADDR), ("random", c.RANDOM_PADDR)])

    def test_the_setup_is_what_the_harness_writes(self):
        system = agent.describe("pc99", prints=True)
        task, settings = system.setup[:agent_tasks.SETUP.size], system.setup[agent_tasks.SETUP.size:]
        magic, seconds, *rest = agent_tasks.SETUP.unpack(task)
        self.assertEqual((magic, int(seconds.rstrip(b"\0"))),
                         (agent_tasks.MAGIC, agent_tasks.REQUEST_SECONDS))
        self.assertFalse(any(any(part) if isinstance(part, bytes) else part for part in rest))
        self.assertEqual(settings, bytes(servers.PROVIDER.size + servers.WEB.size + servers.MAIL.size))  # no key until the harness writes one


class ScenarioDescription(unittest.TestCase):
    def setUp(self) -> None:
        self.empty = scenario.describe("pc99", prints=True)
        c = self.c = scenario.constants(scenario.HEADER)
        self.tool = c.PD_FIRST_TOOL + 1  # has the first and the last buffer
        self.scenario = scenario.Scenario(
            tools={0: scenario.Labels(1, 3), c.SERVER_EMAIL: scenario.Labels()},
            shared={0: 1, c.SERVER_EMAIL: 0},
            buffers=(scenario.Buffer(1, 1, self.tool), scenario.Buffer(0, 3, c.PD_FIRST),
                     scenario.Buffer(2, 3, self.tool)),
            stores=(scenario.Store(2, 3, b"secret"),))
        self.system = scenario.describe("pc99", prints=True, scenario=self.scenario)

    def test_only_the_setup_depends_on_the_scenario(self):
        entries = dict.fromkeys(scenario.PROGRAMS, 0)
        tables = [write_spec.tables(system, entries).splitlines() for system in (self.system, self.empty)]
        self.assertEqual(*map(sorted, tables))  # the order of the checks can differ
        a, b = listed(self.system), listed(self.empty)
        self.assertEqual((a.domains, a.monitor), (b.domains, b.monitor))
        self.assertEqual([d.arguments for d in self.system.domains], [d.arguments for d in self.empty.domains])
        self.assertEqual([d.windows for d in self.system.domains], [d.windows for d in self.empty.domains])
        self.assertEqual(len(self.system.setup), len(self.empty.setup))
        self.assertNotEqual(self.system.setup, self.empty.setup)

    def test_a_server_has_its_buffers_and_nobody_has_an_unused_one(self):
        c, first = self.c, self.c.SCENARIO_TOOLS
        mapped = {(w.object, w.domain): w.vaddr for w in self.system.windows if w.for_server}
        shared = first + c.SCENARIO_BUFFERS + c.SCENARIO_STORES
        self.assertEqual(mapped, {
            (first, self.tool): c.TOOL_BUFFERS_VADDR, (first + 1, c.PD_FIRST): c.SCENARIO_MEMORY_VADDR(1),
            (first + 2, self.tool): c.TOOL_BUFFERS_VADDR + PAGE, (shared, c.PD_FIRST_TOOL): c.TOOL_BUFFERS_VADDR})
        self.assertEqual([self.system.objects[first + n].badges for n in range(4)],
                         [(1, 63), (0, 0), (64, 127), (0, 0)])
        self.assertFalse([w for w in self.empty.windows if w.for_server])

    def test_what_a_scenario_leaves_out_admits_no_label(self):
        used = {0, self.c.SERVER_EMAIL}
        for number, described in enumerate(self.system.objects[:self.c.SCENARIO_TOOLS]):
            if number not in used:
                self.assertEqual((described.label, described.clearance), ("0", "0"))

    def test_a_tool_has_one_kind_of_buffer(self):
        with self.assertRaises(ValueError):
            scenario.describe("pc99", prints=True, scenario=scenario.Scenario(
                shared={1: 0}, buffers=(scenario.Buffer(server=self.tool),)))

    def test_what_does_not_fit_is_refused(self):
        for wrong in ({"stores": (scenario.Store(),) * 5}, {"stores": (scenario.Store(contents=b"x" * 512),)}):
            with self.assertRaises(ValueError):
                scenario.describe("pc99", prints=True, scenario=scenario.Scenario(**wrong))

    def test_the_setup_goes_into_the_image_that_expects_it(self):
        image = b"before" + self.empty.setup + b"after"
        self.assertEqual(scenario.set_up(image, "pc99", True, self.scenario),
                         b"before" + self.system.setup + b"after")
        for other in (b"before", image + image):
            with self.assertRaises(ValueError):
                scenario.set_up(other, "pc99", True, self.scenario)


class BenchmarkDescription(unittest.TestCase):
    def test_the_limits_come_from_the_headers_that_the_build_changed(self):
        usual = benchmark.describe("bcm2711", prints=False)
        with tempfile.TemporaryDirectory() as tmp:
            same = benchmark.describe("bcm2711", prints=False, limits=Path(tmp))
            text = (ROOT / "sandbox/system/include/agentic/system.h").read_text(encoding="utf-8")
            self.assertEqual(text.count("#define CSPACE_BITS 8"), 1)
            (Path(tmp) / "system.h").write_text(text.replace("CSPACE_BITS 8", "CSPACE_BITS 10"), encoding="utf-8")
            high = benchmark.describe("bcm2711", prints=False, limits=Path(tmp))
        self.assertEqual([s.domains[1].cspace.bits for s in (usual, same, high)], [8, 8, 10])
        self.assertEqual([s.grant_slots[1] for s in (usual, same, high)], [1, 1, 1001])

    def test_there_is_none_for_a_pc(self):
        with self.assertRaises(ValueError):
            benchmark.describe("pc99", prints=True)


class NobodyCanPassCapabilitiesOn(unittest.TestCase):
    def test_no_capability_has_the_grant_right(self):
        for image in (sandbox, agent, scenario, benchmark):
            for platform in ("bcm2711",) if image is benchmark else ("pc99", "bcm2711"):
                system = image.describe(platform, prints=True)
                caps = [cap for domain in (*system.domains, system.monitor)
                        for cap in domain.cspace.slots.values() if cap.to.kind == "endpoint"]
                self.assertGreater(len(caps), 20)
                self.assertFalse([cap for cap in caps if "G" in cap.rights])


class WhatTheProofsAssume(unittest.TestCase):
    """What the description decides of the conditions in proofs/refinement (set_up_establishes_state_rel),
    proofs/calls (told) and proofs/integrity (on_plan)."""

    def systems(self):
        for image in (sandbox, agent, scenario, benchmark):
            for platform in ("bcm2711",) if image is benchmark else ("pc99", "bcm2711"):
                yield image.describe(platform, prints=True)
        c = scenario.constants(scenario.HEADER)
        yield scenario.describe("pc99", prints=True, scenario=scenario.Scenario(
            buffers=(scenario.Buffer(server=c.PD_FIRST_TOOL), scenario.Buffer(server=c.PD_FIRST))))

    def test_only_its_server_has_a_buffer_at_the_start(self):
        for system in self.systems():
            frames = {}
            for window in system.windows:
                described = system.objects[window.object]
                if described.kind != "AGENTIC_KIND_BUFFER":
                    continue
                frames[system.monitor.cspace.slots[window.frame].to] = described.server
                if window.for_server:
                    self.assertEqual(described.server, window.domain)
            self.assertTrue(frames)
            for number, domain in enumerate(system.domains):
                servers = {frames[cap.to] for cap in domain.pages.values() if cap.to in frames}
                self.assertLessEqual(servers, {number}, domain.name)

    def test_every_object_has_a_kind_and_a_server_that_exist(self):
        kinds = {f"AGENTIC_KIND_{kind}" for kind in ("BUFFER", "STORE", "TOOL", "SANITISER")}
        for system in self.systems():
            for described in system.objects:
                self.assertIn(described.kind, kinds)
                self.assertIn(described.server, {None, *range(len(system.domains))})

    def test_the_monitor_is_told_what_each_of_its_slots_holds(self):
        """start.c passes these numbers on, and `told` in proofs/calls has one condition for each."""
        for system in self.systems():
            c, own, slots = system.c, system.monitor.cspace, system.monitor.cspace.slots
            self.assertIs(slots[c.seL4_CapInitThreadTCB].to, system.monitor.thread)
            self.assertIs(slots[c.seL4_CapInitThreadCNode].to, own)
            self.assertEqual(slots[c.seL4_CapInitThreadCNode].guard_bits, WORD_BITS - own.bits)
            self.assertEqual(slots[system.control_slot], Cap(system.control, RECEIVE))
            for domain, thread, vspace, cnode in zip(system.domains, system.threads, system.vspaces, system.cnodes):
                self.assertIs(slots[thread].to, domain.thread)
                self.assertIs(slots[vspace].to, domain.vspace)
                if cnode != 0:
                    self.assertEqual(slots[cnode], Cap(domain.cspace))
                    self.assertLess(c.SLOT_GRANT(0) + 2 * c.AGENTIC_MAX_SLOTS, 1 << domain.cspace.bits)
            for described in system.objects:
                if described.endpoint != 0:
                    self.assertEqual((slots[described.endpoint].to.kind, slots[described.endpoint].rights), ("endpoint", CALL))
                    self.assertIsNot(slots[described.endpoint].to, system.control)
                    self.assertEqual(slots[described.signal].to.kind, "notification")
                for page in (described.box, described.view):
                    self.assertTrue(page == 0 or page in system.monitor.pages)
            for window in system.windows:
                self.assertEqual(slots[window.frame].to.kind, "frame")
                self.assertEqual(window.vspace, system.vspaces[window.domain])
            first, count = system.grant_slots
            self.assertFalse(set(range(first, first + count)) & slots.keys())

    def test_who_gets_grants_holds_only_channels(self):
        """`only_channels` in proofs/integrity: a reply or a request then changes no other slot of its CNode."""
        for system in self.systems():
            takers = [domain for domain, cnode in zip(system.domains, system.cnodes) if cnode != 0]
            self.assertTrue(takers)
            for domain in takers:
                for cap in domain.cspace.slots.values():
                    self.assertIn(cap.to.kind, ("endpoint", "notification"), domain.name)
                    self.assertNotIn("G", cap.rights)


def not_tight(system: System, labels: bool = True) -> list[int]:
    """The objects that break tight_config (Agentic_Flow_System.thy), read from the table as
    c_config reads it: an object admits only what its label has, and the buffers of a tool's
    server have at least the tool's label. Without `labels`, start.c drops every label."""

    def bits(expression: str) -> int:
        if expression == agent.EVERYTHING:
            return scenario.EVERYTHING
        return int(expression) if expression.isdigit() else getattr(system.c, expression)

    label = [bits(o.label) if labels else 0 for o in system.objects]
    wrong = []
    for number, described in enumerate(system.objects):
        # A sanitiser admits everything, and memory never admits more than its label (`admits`
        # in core.c), so these two meet the first part whatever the table says.
        if described.kind != "AGENTIC_KIND_TOOL":
            continue
        clearance = bits(described.clearance)
        buffers = [label[n] for n, o in enumerate(system.objects)
                   if o.kind == "AGENTIC_KIND_BUFFER" and described.server is not None
                   and o.server == described.server]
        # A clearance of all 64 bits means no limit, which no label covers.
        if (clearance == scenario.EVERYTHING or clearance & ~label[number]
                or any(label[number] & ~buffer for buffer in buffers)):
            wrong.append(number)
    return wrong


class WhatConfidentialityAssumes(unittest.TestCase):
    """THM-17 covers only an image whose table meets tight_config."""

    def test_the_agent_image_is_covered(self):
        for platform in ("pc99", "bcm2711"):
            for labels in (True, False):  # the unconstrained agent has none
                with self.subTest(platform, labels=labels):
                    self.assertEqual(not_tight(agent.describe(platform, prints=True), labels), [])

    def test_only_the_credential_store_keeps_the_sandbox_image_out(self):
        # A known limit (docs/spec/proofs.md). If this list changes, change the text there.
        for platform in ("pc99", "bcm2711"):
            system = sandbox.describe(platform, prints=True)
            self.assertEqual(not_tight(system), [system.c.OBJECT_CREDENTIAL_STORE])

    def test_a_table_that_breaks_the_condition_is_noticed(self):
        def after(number: str, **changes: str) -> list[int]:
            system = agent.describe("pc99", prints=True)
            described = system.objects[getattr(system.c, number)]
            for name, value in changes.items():
                setattr(described, name, value)
            return not_tight(system)

        email = agent.describe("pc99", prints=True).c.TASK_EMAIL
        self.assertEqual(after("TASK_EMAIL", clearance="LABEL_CREDENTIALS"), [email])
        self.assertEqual(after("TASK_EMAIL", label="AGENTIC_LABEL_ALL", clearance="AGENTIC_LABEL_ALL"), [email])
        self.assertEqual(after("TASK_EMAIL", label="LABEL_CREDENTIALS"), [email])  # its buffer has no label
        self.assertEqual(after("TASK_EMAIL_BUFFER", label="LABEL_CREDENTIALS"), [])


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
