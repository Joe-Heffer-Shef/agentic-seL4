"""What a system consists of, and the parts that every system with the monitor has.

A description such as sandbox.py builds a :class:`System`. It says which kernel objects
exist, which capabilities and pages each protection domain starts with, and which the
monitor does. Nothing here needs the capDL library or the seL4 sources: write_spec.py
turns the result into a capDL specification and into the monitor's tables.

This does for the capDL loader what src/loader.c does for the sandbox's own.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path

from c_constants import Constants

SANDBOX = Path(__file__).resolve().parents[2]
HEADERS = [SANDBOX / path for path in (
    "monitor/include/agentic/core.h",
    "monitor/include/agentic/serve.h",
    "tools/include/agentic/tool.h",
    "system/include/agentic/system.h",
    "system/include/agentic/console.h",
    "system/include/agentic/loader.h",
)]
KERNEL = {"seL4_MaxPrio": 255, "seL4_CapInitThreadTCB": 1, "seL4_CapInitThreadCNode": 2}


def constants() -> Constants:
    return Constants(HEADERS, KERNEL)


PAGE = 4096
WORD_BITS = 64

# Rights: receive, send, reply to a call. No domain gets the kernel's grant right, with
# which it could pass capabilities on. For a page, R and W are what they seem.
RECEIVE = READ = "R"
SEND = "W"
CALL = "WP"
READ_WRITE = "RW"
ALL = "RWGP"

# Where the monitor sees its own view of each buffer, and the mailbox of each server. In
# its address space nothing else is near.
VIEWS_VADDR = 0x60800000
BOXES_VADDR = 0x60900000


@dataclass(eq=False)
class Object:
    """A kernel object. `kind` is endpoint, notification, frame, cnode, thread or vspace."""

    kind: str
    name: str
    data: bytes = b""         # a frame's contents at the start. The rest is zero
    paddr: int | None = None  # of a device's page


@dataclass(frozen=True)
class Cap:
    to: Object
    rights: str = ""
    badge: int = 0
    guard_bits: int = 0  # for a CNode


@dataclass(eq=False)
class CNode(Object):
    bits: int = 0
    slots: dict[int, Cap] = field(default_factory=dict)

    def put(self, slot: int, cap: Cap) -> None:
        if slot in self.slots or not 0 <= slot < 1 << self.bits:
            raise ValueError(f"slot {slot} of {self.name} is in use or does not exist")
        self.slots[slot] = cap


@dataclass(eq=False)
class Domain:
    name: str
    program: str
    priority: int
    max_priority: int  # up to which its thread may raise a priority
    cspace: CNode
    fault_slot: int = 0
    extra_bits: int = 0  # the size of a second CNode that its addresses reach
    pages: dict[int, Cap] = field(default_factory=dict)
    notification: Object | None = None  # bound to its thread
    arguments: list[int] = field(default_factory=list)
    # Addresses that have page tables although no page is there yet.
    windows: list[int] = field(default_factory=list)

    def __post_init__(self) -> None:
        self.thread = Object("thread", self.name)
        self.vspace = Object("vspace", self.name)

    def map(self, vaddr: int, cap: Cap) -> None:
        if vaddr in self.pages or vaddr in self.windows or vaddr % PAGE != 0:
            raise ValueError(f"address {vaddr:#x} of {self.name} is in use or not a page")
        self.pages[vaddr] = cap


@dataclass
class Monitored:
    """An object that the monitor controls. The first four are C expressions or numbers for
    agentic_add_object, and the rest what platform_sel4.c is told."""

    kind: str
    label: str
    clearance: str
    server: int | None
    badges: tuple[int, int] = (0, 0)
    endpoint: int = 0
    signal: int = 0
    box: int = 0
    view: int = 0


@dataclass(frozen=True)
class Window:
    """Where the monitor can map an object for a domain."""

    object: int
    domain: int
    frame: int
    vspace: int
    vaddr: int
    for_server: bool  # mapped before the monitor answers its first request


class System:
    def __init__(self, constants: Constants, domains: int, objects: list[Monitored]) -> None:
        self.c = constants
        self.domains: list[Domain | None] = [None] * domains
        self.objects = objects
        self.windows: list[Window] = []
        # The slots that the monitor has for each domain. 0 means that it has none.
        self.threads = [0] * domains
        self.vspaces = [0] * domains
        self.cnodes = [0] * domains
        self.grant_slots = (0, 0)  # the first, and how many
        self._tool_buffers: dict[int, int] = {}

        c = self.c
        own = CNode("cnode", "monitor", bits=10)
        self.monitor = Domain("monitor", "monitor", c.AGENTIC_PRIORITY_MONITOR,
                              c.AGENTIC_PRIORITY_MONITOR, own)
        own.put(c.seL4_CapInitThreadTCB, Cap(self.monitor.thread))
        own.put(c.seL4_CapInitThreadCNode, Cap(own, guard_bits=WORD_BITS - own.bits))
        self._next = c.seL4_CapInitThreadCNode + 1
        self.control = Object("endpoint", "control")
        self.control_slot = self._keep(Cap(self.control, RECEIVE))

    def _keep(self, cap: Cap) -> int:
        """The monitor needs this capability. Returns the slot that it has for it."""
        slot = self._next
        self.monitor.cspace.put(slot, cap)
        self._next += 1
        return slot

    def reserve_grant_slots(self, count: int) -> None:
        self.grant_slots = (self._next, count)
        self._next += count
        if self._next > 1 << self.monitor.cspace.bits:
            raise ValueError("the monitor's CSpace is too small")

    def held(self) -> int:
        return len(self.monitor.cspace.slots)

    # ------------------------------------------------------------------
    # Domains
    # ------------------------------------------------------------------

    def domain(self, pd: int, name: str, program: str, priority: int, *, fault: Object | None = None,
               extra_bits: int = 0) -> Domain:
        """A domain with an empty CSpace, apart from its fault handler."""
        c = self.c
        if priority >= self.monitor.priority:
            raise ValueError(f"{name} could run before the monitor")
        domain = Domain(name, program, priority, 0, CNode("cnode", name, bits=c.CSPACE_BITS),
                        extra_bits=extra_bits)
        if fault is not None:
            # Without MCS the kernel looks for the handler in the domain's own CSpace.
            domain.fault_slot = c.SLOT_FAULT
            slot = c.TOOL_SLOT_FAULT if extra_bits else c.SLOT_FAULT
            domain.cspace.put(slot, Cap(fault, CALL, c.BADGE_FAULT(pd)))
        self.domains[pd] = domain
        self.threads[pd] = self._keep(Cap(domain.thread))
        self.vspaces[pd] = self._keep(Cap(domain.vspace))
        return domain

    def accept_grants(self, pd: int) -> None:
        """Let the monitor put endpoint capabilities in a domain's CSpace. The capability has
        no guard, so that the monitor names a slot by its number alone."""
        self.cnodes[pd] = self._keep(Cap(self.domains[pd].cspace))

    def console(self, *domains: Domain) -> None:
        """Give domains the serial port, for a kernel that does not print."""
        page = Object("frame", "console", paddr=self.c.CONSOLE_PADDR)
        for domain in domains:
            domain.map(self.c.CONSOLE_VADDR, Cap(page, READ_WRITE))

    # ------------------------------------------------------------------
    # Tools
    # ------------------------------------------------------------------

    def tool(self, number: int, pd: int) -> Object:
        """A tool's endpoint, and how the monitor reaches its server: a mailbox, and a
        notification bound to the server's thread, to which the server has no capability."""
        c, server, name = self.c, self.domains[pd], f"object_{number}"
        endpoint = Object("endpoint", name)
        server.notification = Object("notification", name)
        mailbox = Object("frame", f"{name}_mailbox")
        server.map(c.MAILBOX_VADDR, Cap(mailbox, READ_WRITE))
        described = self.objects[number]
        described.endpoint = self._keep(Cap(endpoint, ALL))
        described.signal = self._keep(Cap(server.notification, SEND, c.AGENTIC_TOOL_MONITOR_BADGE))
        described.box = BOXES_VADDR + number * PAGE
        self.monitor.map(described.box, Cap(mailbox, READ_WRITE))
        return endpoint

    def tool_server(self, number: int, name: str, program: str, reports: Object) -> None:
        """A server receives on its endpoint and saves the callers it answers later in a
        separate CNode (tools/common/main.c). Slot 0 of that holds the CNode itself."""
        c, pd = self.c, self.objects[number].server
        server = self.domain(pd, name, program, c.AGENTIC_PRIORITY_TOOL, fault=reports,
                             extra_bits=c.AGENTIC_TOOL_CLIENT_BITS)
        replies = CNode("cnode", f"{name}_replies", bits=c.AGENTIC_TOOL_CLIENT_BITS)
        replies.put(0, Cap(replies))
        server.cspace.put(c.TOOL_SLOT_ENDPOINT, Cap(self.tool(number, pd), RECEIVE))
        server.cspace.put(c.TOOL_SLOT_REPLIES, Cap(replies))
        server.arguments = [c.TOOL_ADDRESS(c.TOOL_SLOT_ENDPOINT), c.TOOL_ADDRESS(c.TOOL_SLOT_REPLIES),
                            c.MAILBOX_VADDR, c.TOOL_BUFFERS_VADDR, 0, 0]

    # ------------------------------------------------------------------
    # Memory
    # ------------------------------------------------------------------

    def _shared(self, number: int, domains: list[int], vaddr: int, data: bytes = b"") -> Object:
        """A page that the monitor can map for these domains. None has it yet."""
        frame = Object("frame", f"object_{number}", data)
        for pd in domains:
            domain = self.domains[pd]
            if vaddr in domain.pages or vaddr in domain.windows:
                raise ValueError(f"address {vaddr:#x} of {domain.name} is in use")
            domain.windows.append(vaddr)
            self.windows.append(Window(number, pd, self._keep(Cap(frame, READ_WRITE)),
                                       self.vspaces[pd], vaddr, pd == self.objects[number].server))
        return frame

    def buffer(self, number: int, domains: list[int], vaddr: int) -> Object:
        """A buffer is wiped when it is revoked, for which the monitor has a view of it."""
        frame = self._shared(number, domains, vaddr)
        view = VIEWS_VADDR + number * PAGE
        self.monitor.map(view, Cap(frame, READ_WRITE))
        self.objects[number].view = view
        return frame

    def tool_buffer(self, number: int, domains: list[int], vaddr: int) -> None:
        """A buffer that clients share with a tool server, which has it for good. A server's
        buffers are in the order that badges select them."""
        c, pd = self.c, self.objects[number].server
        index = self._tool_buffers.get(pd, 0)
        if index >= c.AGENTIC_TOOL_BUFFERS:
            raise ValueError(f"too many buffers for {self.domains[pd].name}")
        self._tool_buffers[pd] = index + 1
        frame = self.buffer(number, domains, vaddr)
        self.domains[pd].map(c.TOOL_BUFFERS_VADDR + index * PAGE, Cap(frame, READ_WRITE))
        self.domains[pd].arguments[4] = index + 1
        # Badge 0 is not valid, so the first buffer has one badge fewer.
        self.objects[number].badges = (c.AGENTIC_TOOL_BUF_BADGE(index, 1 if index == 0 else 0),
                                       c.AGENTIC_TOOL_BUF_BADGE(index, c.AGENTIC_TOOL_BUF_BADGES))

    def store(self, number: int, domains: list[int], vaddr: int, data: bytes = b"") -> None:
        """The monitor never looks into a store."""
        self._shared(number, domains, vaddr, data)

    def sink(self, server: int, reader: int) -> None:
        """A page for a server's outbound data, and the domain that reads it."""
        page = Object("frame", "sink")
        self.domains[server].map(self.c.SINK_VADDR, Cap(page, READ_WRITE))
        self.domains[reader].map(self.c.SINK_VADDR, Cap(page, READ))
        self.domains[server].arguments[5] = self.c.SINK_VADDR
