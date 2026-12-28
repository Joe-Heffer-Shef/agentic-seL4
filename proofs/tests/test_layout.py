"""proofs/calls/Agentic_Agent_Layout.thy says what the image's description says."""

from __future__ import annotations

import re
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "proofs"), str(ROOT / "sandbox" / "system" / "capdl")]

import agent  # noqa: E402
import layout  # noqa: E402
import write_spec  # noqa: E402


class LayoutTests(unittest.TestCase):
    def setUp(self) -> None:
        self.system = agent.describe("bcm2711", prints=False)

    def test_the_theory_is_up_to_date(self):
        self.assertEqual(layout.THEORY.read_text(encoding="utf-8"), layout.current(),
                         "run python3 proofs/layout.py --write")

    def test_a_kernel_that_prints_gives_the_same_layout(self):
        self.assertEqual(layout.theory(agent.describe("bcm2711", prints=True)), layout.current())

    def test_every_slot_is_in_the_theory(self):
        text = layout.current()
        slots = sum(len(d.cspace.slots) for d in (*self.system.domains, self.system.monitor))
        slots += sum(cap.to.kind == "cnode" for d in self.system.domains for cap in d.cspace.slots.values())
        self.assertEqual(len(re.findall(r"\(\d+, \w+(?: \d+)?, \[", text)), slots)

    def test_the_plan_has_every_slot_that_the_monitor_is_told(self):
        """The numbers come from the C tables here, and not from the description."""
        tables = write_spec.tables(self.system, dict.fromkeys(agent.PROGRAMS, 0))
        rows = {name: [row.split(", ") for row in re.findall(r"^    \{(.*)\},$", body, re.M)] for name, body in
                re.findall(r"^static const struct \w+ (\w+)\[\] = \{\n(.*?)^\};", tables, re.M | re.S)}
        said = {name: int(value) for name, value in re.findall(r"^    \.(\w+) = (\d+),$", tables, re.M)}
        plan = layout.plan(self.system)
        expected = {0: "Unused", said["control"]: "Control"}
        expected |= {int(row[0]): "Thread" for row in rows["domains"]}
        expected |= {int(row[1]): "DomainCNode 64 8" for row in rows["domains"] if row[1] != "0"}
        expected |= {int(row[0]): "Endpoint" for row in rows["objects"] if row[0] != "0"}
        expected |= {int(row[1]): "Notification" for row in rows["objects"] if row[1] != "0"}
        expected |= {int(row[2]): "Frame" for row in rows["windows"]}
        expected |= {int(row[3]): "AddressSpace" for row in rows["windows"]}
        expected |= {said["first_grant_slot"] + i: "Spare" for i in range(said["grant_slot_count"])}
        self.assertEqual(plan, expected)

    def test_a_slot_with_two_uses_is_refused(self):
        self.system.control_slot = self.system.threads[0]
        with self.assertRaises(ValueError):
            layout.plan(self.system)


if __name__ == "__main__":
    unittest.main()
