#!/usr/bin/env python3
"""Write the description of the agent's image as an Isabelle theory.

Usage: layout.py [--write]

``proofs/calls/Agentic_Agent_Layout.thy`` says which capability each slot holds at the start,
and which slots the monitor is told to use for what. Both come from the description that the
capDL specification is made from (``sandbox/system/capdl/``). Isabelle checks that they fit
each other, and ``proofs/tests/test_layout.py`` that the file is up to date. With ``--write``
this replaces the file. Otherwise it says whether that is needed.
"""

from __future__ import annotations

import sys
from collections import defaultdict
from pathlib import Path
from typing import TYPE_CHECKING

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "sandbox" / "system" / "capdl"))

import agent  # noqa: E402

if TYPE_CHECKING:
    from system import Cap, CNode, Object, System

THEORY = ROOT / "proofs" / "calls" / "Agentic_Agent_Layout.thy"
RIGHTS = {"R": "Receive", "W": "Send", "G": "Grant", "P": "Grant_Reply"}
NUMBERED = {"cnode": "CNode_number", "endpoint": "Endpoint_number", "notification": "Notification_number",
            "frame": "Page_number", "interrupt": "Device_of", "ports": "Device_of"}


class Names:
    """The name of each kernel object in the theory."""

    def __init__(self, system: System) -> None:
        self.names: dict[Object, str] = {system.monitor.thread: "The_Monitor", system.monitor.cspace: "Its_CNode"}
        self.count: dict[str, int] = defaultdict(int)
        self.cnodes: list[tuple[int, CNode]] = []  # with the number of the domain
        for number, domain in enumerate(system.domains):
            self.names[domain.thread] = f"Thread_of {number}"
            self.names[domain.vspace] = f"Space_of {number}"
        for number, domain in enumerate(system.domains):
            self._add_cnode(number, domain.cspace)

    def _add_cnode(self, number: int, cnode: CNode) -> None:
        """This CNode, and those that a domain reaches through it."""
        if cnode in self.names:
            return
        self.names[cnode] = f"CNode_number {len(self.cnodes)}"
        self.cnodes.append((number, cnode))
        for cap in cnode.slots.values():
            if cap.to.kind == "cnode":
                self._add_cnode(number, cap.to)

    def __getitem__(self, thing: Object) -> str:
        if thing not in self.names:
            kind = NUMBERED[thing.kind]
            self.names[thing] = f"{kind} {self.count[kind]}"
            self.count[kind] += 1
        return self.names[thing]

    def slots(self, slots: dict[int, Cap], indent: str) -> str:
        rows = [f"({slot}, {self[cap.to]}, [{', '.join(RIGHTS[r] for r in cap.rights)}])"
                for slot, cap in sorted(slots.items())]
        return "[" + f",\n{indent}".join(rows) + "]"


def plan(system: System) -> dict[int, str]:
    """What start.c tells the monitor about its slots (write_spec.tables)."""
    c, uses = system.c, {0: "Unused"}  # start.c copies from slot 0 to see which slots are full

    def use(slot: int, what: str) -> None:
        if slot != 0 and uses.setdefault(slot, what) != what:
            raise ValueError(f"slot {slot} is for {uses[slot]} and for {what}")

    use(system.control_slot, "Control")
    for pd, domain in enumerate(system.domains):
        use(system.threads[pd], "Thread")
        use(system.cnodes[pd], f"DomainCNode {c.SLOT_GRANT(0)} {domain.cspace.bits}")
    for described in system.objects:
        use(described.endpoint, "Endpoint")
        use(described.signal, "Notification")
    for window in system.windows:
        use(window.frame, "Frame")
        use(window.vspace, "AddressSpace")
    first, count = system.grant_slots
    for slot in range(first, first + count):
        use(slot, "Spare")
    return uses


def theory(system: System) -> str:
    names = Names(system)
    monitor = names.slots(system.monitor.cspace.slots, " " * 5)
    cnodes = ",\n     ".join(
        f"\\<lparr>owner = {number}, size_bits = {cnode.bits}, holds =\n      {names.slots(cnode.slots, ' ' * 7)}\\<rparr>"
        for number, cnode in names.cnodes)
    uses = ",\n     ".join(f"({slot}, {what})" for slot, what in sorted(plan(system).items()))
    return f"""(* Written by proofs/layout.py from sandbox/system/capdl/agent.py. Do not edit it. *)

theory Agentic_Agent_Layout
  imports Agentic_Layout
begin

text \\<open>What each slot holds in the image that runs an agent, on the Raspberry Pi 4.\\<close>

definition agent_layout :: layout where
  "agent_layout = \\<lparr>
    domains = {len(system.domains)},
    monitor_bits = {system.monitor.cspace.bits},
    monitor_holds =
    {monitor},
    cnodes =
    [{cnodes}]\\<rparr>"

text \\<open>What \\<open>start.c\\<close> tells the monitor that its slots are for.\\<close>

definition agent_plan :: "(nat \\<times> slot_use) list" where
  "agent_plan =
    [{uses}]"

theorem agent_layout_fits: "layout_fits agent_layout agent_plan"
  by code_simp

theorem agent_layout_apart: "layout_apart agent_layout"
  by code_simp

end
"""


def current() -> str:
    return theory(agent.describe("bcm2711", prints=False))


def main() -> int:
    if sys.argv[1:] == ["--write"]:
        THEORY.write_text(current(), encoding="utf-8")
        return 0
    if sys.argv[1:]:
        print(__doc__, file=sys.stderr)
        return 2
    if THEORY.is_file() and THEORY.read_text(encoding="utf-8") == current():
        return 0
    print(f"{THEORY.relative_to(ROOT)} is out of date. Run: python3 proofs/layout.py --write", file=sys.stderr)
    return 1


if __name__ == "__main__":
    sys.exit(main())
