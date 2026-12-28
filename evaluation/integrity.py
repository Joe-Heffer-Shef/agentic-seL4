"""Who has authority over whom, for seL4's integrity theorem.

The theorem needs a policy that contains the authority that every capability and page table
gives, and that is well-formed for the untrusted domain that runs.
``proofs/theories/Agentic_Integrity_Policy.thy`` proves that such a policy exists if the
authority keeps three rules (``keeps_rules``). :func:`broken_rules` tests them on what
``capabilities.py`` reads from the kernel's list.

A capability gives the authority that ``cap_auth_conferred`` in l4v's ``Access.thy`` says.
Each domain is a party that includes its thread, CSpace, address space and private pages. Each
endpoint, notification and shared page is a party of its own. What the monitor holds needs no
test beyond the grant right, because the rules let it control everyone.
"""

from __future__ import annotations

from collections import defaultdict
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from capabilities import Snapshot

Edge = tuple[str, str, str]  # who, authority, over whom

# What a right to an endpoint gives. The grant right gives every authority, but the rules
# need no other than this one. To call, a capability needs the right to send as well.
ENDPOINT = {"R": "Receive", "W": "SyncSend", "G": "Grant"}
NOTIFICATION = {"R": "Receive", "W": "Notify"}
PAGE = {"R": "Read", "W": "Write"}


def authority(snapshot: Snapshot) -> set[Edge]:
    owners = {domain.cspace: domain.name for domain in snapshot.domains}
    users: dict[str, set[str]] = defaultdict(set)
    for domain in snapshot.domains:
        frames = [frame for frame, _ in domain.pages.values()]
        for thing in (*domain.tables, *frames, *(target for target, _ in domain.caps.values())):
            users[thing].add(domain.name)

    def party(domain: str, thing: str) -> str:
        """What only one domain has is part of that domain."""
        return owners.get(thing) or (domain if users[thing] == {domain} else thing)

    held: set[Edge] = set()
    for domain in snapshot.domains:
        name = domain.name
        # Without MCS, a thread holds the master of its own reply capabilities, which the
        # list leaves out. It gives every authority over the thread itself.
        held |= {(name, what, name) for what in ("Control", "Grant", "Call", "Receive")}
        for target, attributes in domain.caps.values():
            rights = attributes.split(",")[0]
            if target.endswith("_ep"):
                held |= {(name, ENDPOINT[r], target) for r in rights if r in ENDPOINT}
                if "W" in rights and "P" in rights:
                    held.add((name, "Call", target))
            elif target.endswith("_notification"):
                held |= {(name, NOTIFICATION[r], target) for r in rights if r in NOTIFICATION}
            else:
                held.add((name, "Control", party(name, target)))
        held |= {(name, "Control", party(name, table)) for table in domain.tables}
        for frame, rights in domain.pages.values():
            held |= {(name, PAGE[r], party(name, frame)) for r in rights if r in PAGE}
    return held | {("the monitor", "Grant", f"the endpoint {where}") for where in snapshot.every_right}


def broken_rules(held: set[Edge], agent: str) -> list[str]:
    """`keeps_rules held agent` in the theory. Empty if it holds."""
    found = [f"{who} can pass capabilities on through {whom}"
             for who, what, whom in sorted(held) if what == "Grant" and (who != whom or (whom, "Control", whom) not in held)]
    found += [f"{agent} controls {whom}"
              for who, what, whom in sorted(held) if (who, what) == (agent, "Control") and whom != agent]
    found += [f"{who} uses {whom} as an endpoint"
              for who, what, whom in sorted(held)
              if what in ("Call", "Receive") and who != whom
              and (whom == agent or (whom, "Grant", whom) in held)]
    return found
