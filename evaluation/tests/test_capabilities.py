"""How capabilities.py reads and judges the kernel's list, without QEMU."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

EVAL_DIR = Path(__file__).resolve().parent.parent
if str(EVAL_DIR) not in sys.path:
    sys.path.insert(0, str(EVAL_DIR))

import capabilities as c  # noqa: E402
import integrity  # noqa: E402

ROOT = EVAL_DIR.parent

NAMES = ["supervisor", "agent"]

# Two domains that share one page. Every domain has page tables of its own, and the
# kernel's half of the address space is in each of them.
DOMAIN = """0xa{n}_cnode {{
{caps}}}
0xb{n}_pd {{
0x0: pdpt_0xb{n}_0000
0x1ff: pdpt_0xb{n}_0511
}}
pdpt_0xb{n}_0000 {{
0x0: pd_0xc{n}_0000
0x1: pd_0xc{n}_0001
}}
pd_0xc{n}_0000 {{
0x2: pt_0xd{n}_0002
}}
pt_0xd{n}_0002 {{
0x1: frame_0xe{n}_0001 (RWX)
}}
pd_0xc{n}_0001 {{
0x100: pt_0xd{n}_0256
}}
pt_0xd{n}_0256 {{
0x5: frame_0xe{n}_0005 ({rights})
}}
pdpt_0xb{n}_0511 {{
0x1fe: pd_0xfff_0510
}}
pd_0xfff_0510 {{
0x0: frame_0xfff_0000 (RWX)
}}
0x{n}_tcb {{
cspace: 0xa{n}_cnode (guard: 0, guard_size: 56)
vspace: 0xb{n}_pd
}}
"""
OWN = {"supervisor": "0x8: 0x90_ep (WP, badge: 1)\n0x9: 0x91_ep (R)\n",
       "agent": "0x9: 0x91_ep (W, badge: 3)\n"}
MONITOR = {1: 12, 2: 10, 3: 4, 4: 1}


def listing(supervisor: str = "", agent: str = "", private: str = "0x2000", monitor=MONITOR,
            left: str = "snapshot: left 3 of kind 4\n") -> str:
    frames = "".join(f"frame_0xe{n}_0001 = frame (4k, paddr: {paddr})\n"
                     f"frame_0xe{n}_0005 = frame (4k, paddr: 0x9000)\n"
                     for n, paddr in ((1, "0x1000"), (2, private)))
    # The kernel lists the newest thread first.
    caps = (DOMAIN.format(n=2, caps=OWN["agent"] + agent, rights="R")
            + DOMAIN.format(n=1, caps=OWN["supervisor"] + supervisor, rights="RWX"))
    own = "".join(f"snapshot: monitor slot {slot:#x} kind {kind}\n" for slot, kind in monitor.items())
    return ("arch x86_64\nobjects {\n"
            f"{frames}}}\ncaps {{\n{caps}}}\nirq maps {{\n}}\n{own}{left}{''.join(c.ENDS)}")


class ReadingTests(unittest.TestCase):
    def test_finds_capabilities_and_pages(self):
        snapshot = c.parse(listing(), NAMES)
        self.assertEqual([d.name for d in snapshot.domains], ["supervisor", "agent"])
        agent = snapshot.domains[1]
        self.assertEqual(agent.caps, {9: ("0x91_ep", "W, badge: 3")})
        self.assertEqual(agent.pages, {0x401000: ("0x2000", "RWX"), 0x60005000: ("0x9000", "R")})

    def test_refuses_what_is_not_complete(self):
        for text in (listing().replace(c.ENDS[0], ""), listing().replace(c.ENDS[1], ""),
                     listing().replace("irq maps", ""), listing().replace("pt_0xd2_0002 {", "x {")):
            with self.assertRaises(c.SnapshotError):
                c.parse(text, NAMES)
        with self.assertRaises(c.SnapshotError):
            c.parse(listing(), NAMES[:1])

    def test_report_names_who_is_at_the_other_end(self):
        text = c.report("test", c.parse(listing(), NAMES))
        self.assertIn("slot 8: endpoint received by the monitor: send, reply, badge 1", text)
        self.assertIn("slot 9: endpoint received by supervisor: send, badge 3", text)
        self.assertIn("page 0x60005000: R, shared with supervisor (RW)", text)
        self.assertNotIn("0x401000", text)


    def test_a_page_of_a_device_is_for_drivers_only(self):
        text = listing(private="0xfe201000")  # a serial port of the Raspberry Pi 4
        self.assertIn("agent, address 0x401000: it controls a device",
                      c.problems(c.parse(text, NAMES), set()))
        network = c.parse(text, ["supervisor", "network"])
        self.assertFalse([p for p in c.problems(network, set()) if "device" in p])

    def test_the_kernel_is_corrected_only_where_it_prints_the_list(self):
        patch = (ROOT / "sandbox/system/kernel-list.patch").read_text(encoding="utf-8")
        self.assertEqual({line.split()[1].partition("/")[2] for line in patch.splitlines()
                          if line.startswith(("--- ", "+++ "))}, {"src/arch/arm/64/machine/capdl.c"})


class IntegrityTests(unittest.TestCase):
    def broken(self, **changes) -> list[str]:
        return integrity.broken_rules(integrity.authority(c.parse(listing(**changes), NAMES)), "agent")

    def test_authority_is_what_the_capabilities_give(self):
        held = integrity.authority(c.parse(listing(), NAMES))
        self.assertIn(("supervisor", "Call", "0x90_ep"), held)
        self.assertIn(("supervisor", "Receive", "0x91_ep"), held)
        self.assertIn(("agent", "SyncSend", "0x91_ep"), held)
        self.assertNotIn(("agent", "Call", "0x91_ep"), held)
        self.assertIn(("agent", "Read", "0x9000"), held)
        self.assertNotIn(("agent", "Write", "0x9000"), held)
        self.assertIn(("agent", "Write", "agent"), held)
        self.assertEqual({whom for who, what, whom in held if (who, what) == ("agent", "Control")}, {"agent"})

    def test_a_system_that_keeps_the_rules(self):
        self.assertEqual(self.broken(), [])
        # A device that only one domain has is part of it.
        self.assertEqual(self.broken(agent="0x20: 0x3_0_irq\n"), [])

    def test_each_rule_can_be_broken(self):
        for changes, problem in (
                ({"agent": "0x20: 0x91_ep (WG)\n"}, "agent can pass capabilities on through 0x91_ep"),
                ({"left": "snapshot: every right held in slot 0x3\n"}, "the monitor can pass capabilities on"),
                ({"agent": "0x20: 0xa1_cnode (guard: 0, guard_size: 0)\n"}, "agent controls supervisor"),
                ({"agent": "0x20: 0x77_untyped\n", "supervisor": "0x20: 0x77_untyped\n"},
                 "agent controls 0x77_untyped")):
            with self.subTest(problem):
                found = self.broken(**changes)
                self.assertEqual(len(found), 1, found)
                self.assertIn(problem, found[0])
        for held, problem in (
                ({("tool", "Receive", "agent")}, "tool uses agent as an endpoint"),
                ({("tool", "Call", "other"), ("other", "Grant", "other"), ("other", "Control", "other")},
                 "tool uses other as an endpoint"),
                ({("tool", "Grant", "tool")}, "tool can pass capabilities on through tool")):
            self.assertEqual(integrity.broken_rules(held, "agent"), [problem])

    def test_a_shared_page_table_gives_control(self):
        text = listing().replace("pt_0xd2_0002", "pt_0xd1_0002")
        held = integrity.authority(c.parse(text, NAMES))
        self.assertTrue(integrity.broken_rules(held, "agent"))

    def test_the_rules_are_those_of_the_theory(self):
        theory = (ROOT / "proofs/theories/Agentic_Integrity_Policy.thy").read_text(encoding="utf-8")
        rules = theory.split("definition keeps_rules", 1)[1].split("text", 1)[0]
        for what in ("Grant", "Control", "Call", "Receive"):
            self.assertIn(f", {what}, ", rules)


class RuleTests(unittest.TestCase):
    def found(self, may_inspect=frozenset(), **changes) -> list[str]:
        return c.problems(c.parse(listing(**changes), NAMES), set(may_inspect))

    def test_accepts_a_system_that_keeps_the_rules(self):
        self.assertEqual(self.found(), [])

    def test_agent_with_too_much(self):
        for cap, problem in (("0x90_ep (W)", "send requests to the monitor"),
                             ("0x91_ep (WG)", "pass capabilities on"),
                             ("0xa1_cnode (guard: 0, guard_size: 0)", "controls the CSpace of supervisor"),
                             ("0xa2_cnode (guard: 0, guard_size: 0)", "controls the CSpace of agent"),
                             ("0x1_tcb", "of kind tcb"), ("0x77_untyped", "of kind untyped"),
                             ("irq_control", "of kind control"), ("0x3_0_irq", "controls a device"),
                             ("0x2f80x2ff_io_port", "controls a device"),
                             ("frame_0xe1_0005 (RW)", "of kind")):
            with self.subTest(cap):
                found = self.found(agent=f"0x20: {cap}\n")
                self.assertEqual(len(found), 1, found)
                self.assertIn(problem, found[0])

    def test_what_the_integrity_theorem_does_not_allow(self):
        for left, problem in (("snapshot: left 1 of kind 20\n", "control of the scheduler's domains"),
                              ("snapshot: every right left in slot 0x1a\n", "every right is left in slot 0x1a"),
                              ("snapshot: every right held in slot 0x3\n", "every right is held in slot 0x3")):
            with self.subTest(left):
                found = self.found(left=left)
                self.assertEqual(len(found), 1, found)
                self.assertIn(problem, found[0])

    def test_only_named_domains_may_inspect(self):
        cap = "0x21: 0xa2_cnode (guard: 0, guard_size: 0)\n"
        self.assertEqual(self.found({"supervisor"}, supervisor=cap), [])
        self.assertEqual(len(self.found(supervisor=cap)), 1)

    def test_shared_reply_cnode(self):
        cap = "0x21: 0x55_cnode (guard: 0, guard_size: 0)\n"
        self.assertEqual(self.found(agent=cap), [])
        self.assertIn("share a CNode", self.found(agent=cap, supervisor=cap)[0])

    def test_private_memory_that_is_shared(self):
        found = self.found(private="0x1000")
        self.assertEqual(len(found), 2, found)
        self.assertIn("a page of", found[0])

    def test_monitor_with_too_much(self):
        self.assertIn("kind 2", self.found(monitor=MONITOR | {9: 2})[0])
        self.assertEqual(len(self.found(monitor={3: 4})), 1)


class SpecificationTests(unittest.TestCase):
    DOMAINS = ["next client", "fs"]

    def test_domains_are_in_the_order_of_the_specification(self):
        spec = '.name = "domain_fs_tcb",\n.name = "monitor_tcb",\n.name = "domain_next_client_tcb",\n.name = "fs_ep",\n'
        self.assertEqual(c.names_in_specification(spec, self.DOMAINS), ["fs", "next client"])

    def test_a_missing_or_extra_thread_is_an_error(self):
        for spec in ('.name = "domain_fs_tcb",\n', '.name = "domain_fs_tcb",\n.name = "monitor_tcb",\n'
                     '.name = "domain_next_client_tcb",\n.name = "domain_other_tcb",\n'):
            with self.assertRaises(c.SnapshotError):
                c.names_in_specification(spec, self.DOMAINS)


class RecordedTests(unittest.TestCase):
    def test_every_image_is_recorded(self):
        self.assertEqual(set(c.RESULTS.glob("*.txt")),
                         {c.recorded_path(image, platform) for image in c.IMAGES
                          for platform in ("pc99", "bcm2711")})


if __name__ == "__main__":
    unittest.main()
