"""What a system consists of, and the parts that every system with the monitor has.

A description such as sandbox.py builds a :class:`System`. It says which kernel objects
exist, which capabilities and pages each protection domain starts with, and which the
monitor does. Nothing here needs the capDL library or the seL4 sources: write_spec.py
turns the result into a capDL specification and into the monitor's tables.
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
    "system/include/agentic/task.h",
    "system/include/agentic/uart.h",
    "system/include/agentic/clock.h",
    "system/include/agentic/random.h",
    "tools/include/agentic/link.h",
)]
KERNEL = {"seL4_MaxPrio": 255, "seL4_CapInitThreadTCB": 1, "seL4_CapInitThreadCNode": 2,
          "seL4_PageBits": 12}


def constants(*more: Path, copies: Path | None = None) -> Constants:
    """From the headers that every image has, and any of its own. A header that is also in
    `copies` is read from there."""
    headers = [*HEADERS, *more]
    if copies is not None:
        headers = [copies / path.name if (copies / path.name).is_file() else path for path in headers]
    return Constants(headers, KERNEL)


PAGE = 4096
WORD_BITS = 64

# Rights: receive, send, reply to a call. No domain gets the kernel's grant right, with
# which it could pass capabilities on. For a page, R and W are what they seem.
RECEIVE = READ = "R"
SEND = "W"
CALL = "WP"
READ_WRITE = "RW"

# Where the monitor sees its own view of each buffer, and the mailbox of each server. In
# its address space nothing else is near.
VIEWS_VADDR = 0x60800000
BOXES_VADDR = 0x60900000
FLAGS_VADDR = 0x60A00000

# A tool server's arguments that are not set for every one, as tools/common/main.c numbers them.
BUFFER_COUNT, SINK, LINK, NETWORK, SECONDS, ALLOWED, PRIVATE = range(4, 11)


@dataclass(frozen=True)
class Setup:
    """A part of the block that a harness replaces in the finished image (System.setup)."""

    offset: int
    length: int


@dataclass(eq=False)
class Object:
    """A kernel object. `kind` is endpoint, notification, frame, cnode, thread, vspace,
    interrupt or ports."""

    kind: str
    name: str
    data: bytes | Setup = b""  # a frame's contents at the start. The rest is zero
    paddr: int | None = None   # of a device's page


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
class Interrupt(Object):
    """`line` is the number that the platform's interrupt controller has for the device."""

    line: int = 0
    vector: int = 0  # the kernel's number for it on pc99, where any that is free will do
    signals: Cap | None = None


@dataclass(eq=False)
class Ports(Object):
    """The I/O ports of a device on pc99."""

    first: int = 0
    last: int = 0


@dataclass(eq=False)
class Domain:
    name: str
    program: str
    priority: int
    max_priority: int  # up to which its thread may raise a priority
    cspace: CNode
    fault_slot: int = 0
    extra_bits: int = 0  # the size of a second CNode that its addresses reach
    stack_pages: int = 16  # nothing is mapped below them
    pages: dict[int, Cap] = field(default_factory=dict)
    notification: Object | None = None  # bound to its thread
    arguments: list[int | Setup] = field(default_factory=list)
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
    def __init__(self, constants: Constants, platform: str, domains: int,
                 objects: list[Monitored], monitor_bits: int = 10) -> None:
        self.c = constants
        self.arm = platform == "bcm2711"
        self.domains: list[Domain | None] = [None] * domains
        self.objects = objects
        self.windows: list[Window] = []
        # The slots that the monitor has for each domain. 0 means that it has none.
        self.threads = [0] * domains
        self.vspaces = [0] * domains
        self.cnodes = [0] * domains
        self.grant_slots = (0, 0)  # the first, and how many
        self._tool_buffers: dict[int, int] = {}
        # A block that a harness replaces in the finished image, and C that checks its layout.
        self.setup = b""
        self.checks: list[str] = []
        self.headers: list[str] = []  # that the checks need, beside those that every image has
        # Where the monitor sees the rows about its objects and windows, if they are in the block.
        self.rows: tuple[int, int] | None = None
        # A flag in the block, and its C expression, with which no object has a label.
        self.no_labels = "0"
        self._vectors = 0
        self.events: dict[int, Object] = {}  # what wakes the domains that drive a device

        c = self.c
        own = CNode("cnode", "monitor", bits=monitor_bits)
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

    def follower(self, pd: int, name: str, program: str, priority: int, reports: Object,
                 leader: Domain) -> Domain:
        """A domain that takes commands from another and reports to it."""
        c, commands = self.c, Object("endpoint", f"{name} commands")
        domain = self.domain(pd, name, program, priority, fault=reports)
        domain.cspace.put(c.SLOT_REPORTS, Cap(reports, SEND, c.BADGE_REPORT(pd)))
        domain.cspace.put(c.SLOT_COMMANDS, Cap(commands, RECEIVE))
        leader.cspace.put(c.SLOT_COMMANDS_TO(pd), Cap(commands, SEND))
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
        described.endpoint = self._keep(Cap(endpoint, CALL))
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
                            c.MAILBOX_VADDR, c.TOOL_BUFFERS_VADDR, 0, 0, 0, 0, 0, 0, 0]

    # ------------------------------------------------------------------
    # Memory
    # ------------------------------------------------------------------

    def _shared(self, number: int, places: dict[int, int], data: bytes | Setup = b"") -> Object:
        """A page that the monitor can map for these domains, each at its address. None has it
        yet."""
        frame = Object("frame", f"object_{number}", data)
        for pd, vaddr in places.items():
            domain = self.domains[pd]
            if vaddr in domain.pages or vaddr in domain.windows:
                raise ValueError(f"address {vaddr:#x} of {domain.name} is in use")
            domain.windows.append(vaddr)
            self.window(number, frame, pd, vaddr)
        return frame

    def window(self, number: int, frame: Object, pd: int, vaddr: int) -> None:
        """Let the monitor map a page for a domain, which has page tables for the address."""
        self.windows.append(Window(number, pd, self._keep(Cap(frame, READ_WRITE)),
                                   self.vspaces[pd], vaddr, pd == self.objects[number].server))

    def badges(self, index: int) -> tuple[int, int]:
        """The first and the last badge that select a server's buffer. Badge 0 is not valid, so
        the first buffer has one badge fewer."""
        c = self.c
        return (c.AGENTIC_TOOL_BUF_BADGE(index, 1 if index == 0 else 0),
                c.AGENTIC_TOOL_BUF_BADGE(index, c.AGENTIC_TOOL_BUF_BADGES))

    def buffer(self, number: int, domains: list[int], vaddr: int) -> Object:
        """A buffer is wiped when it is revoked, for which the monitor has a view of it."""
        frame = self._shared(number, dict.fromkeys(domains, vaddr))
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
        self.domains[pd].arguments[BUFFER_COUNT] = index + 1
        self.objects[number].badges = self.badges(index)

    def store(self, number: int, domains: list[int], vaddr: int, data: bytes | Setup = b"",
              elsewhere: dict[int, int] | None = None) -> None:
        """The monitor never looks into a store. `elsewhere` has the domains that would find it
        at another address."""
        self._shared(number, dict.fromkeys(domains, vaddr) | (elsewhere or {}), data)

    def sink(self, server: int, reader: int) -> None:
        """A page for a server's outbound data, and the domain that reads it."""
        page = Object("frame", "sink")
        self.domains[server].map(self.c.SINK_VADDR, Cap(page, READ_WRITE))
        self.domains[reader].map(self.c.SINK_VADDR, Cap(page, READ))
        self.domains[server].arguments[SINK] = self.c.SINK_VADDR

    def flags(self, part: Setup, no_labels: str) -> None:
        """Let the monitor read the flags in the setup."""
        self.monitor.map(FLAGS_VADDR, Cap(Object("frame", "flags", part), READ))
        self.no_labels = no_labels

    # ------------------------------------------------------------------
    # Devices, and the services outside the system
    # ------------------------------------------------------------------

    def _driver(self, pd: int, name: str, line: int, reports: Object) -> Domain:
        """A domain that waits for a device's interrupt and does not serve clients."""
        c = self.c
        domain = self.domain(pd, name, name, c.AGENTIC_PRIORITY_TOOL, fault=reports)
        events = self.events[pd] = Object("notification", name)
        interrupt = Interrupt("interrupt", name, line=line, vector=self._vectors,
                              signals=Cap(events, SEND, c.NETWORK_EVENT_IRQ))
        self._vectors += 1
        domain.cspace.put(c.NETWORK_SLOT_IRQ, Cap(interrupt))
        domain.cspace.put(c.NETWORK_SLOT_EVENTS, Cap(events, RECEIVE))
        return domain

    def network(self, pd: int, name: str, reports: Object) -> None:
        """The domain with the serial port that leads out of the system."""
        c = self.c
        domain = self._driver(pd, name, c.UART_IRQ if self.arm else c.UART_IRQ_PIN, reports)
        self.serial_port(domain, c.NETWORK_SLOT_UART)

    def serial_port(self, domain: Domain, slot: int) -> None:
        """The port that leads out of the system, to be polled if the domain has no interrupt."""
        c = self.c
        if self.arm:
            page = Object("frame", "uart", paddr=c.UART_PADDR)
            domain.map(c.UART_VADDR, Cap(page, READ_WRITE))
        else:
            ports = Ports("ports", "uart", first=c.UART_FIRST_PORT, last=c.UART_FIRST_PORT + 7)
            domain.cspace.put(slot, Cap(ports))

    def clock(self, pd: int, name: str, reports: Object) -> None:
        """The domain that wakes others once a second. On bcm2711 it polls its device, in turn
        with the agents: a lower priority would let one that never stops take away its time."""
        c = self.c
        if self.arm:
            domain = self.domain(pd, name, name, c.PRIORITY_AGENT, fault=reports)
            page = Object("frame", "clock", paddr=c.CLOCK_PADDR)
            domain.map(c.CLOCK_VADDR, Cap(page, READ_WRITE))
        else:
            domain = self._driver(pd, name, c.CLOCK_IRQ_PIN, reports)
            ports = Ports("ports", "clock", first=c.CLOCK_FIRST_PORT, last=c.CLOCK_FIRST_PORT + 1)
            domain.cspace.put(c.CLOCK_SLOT_PORTS, Cap(ports))

    def ticks(self, network: int, clock: int) -> None:
        """Tell the network domain when a second has passed."""
        c = self.c
        self.domains[clock].cspace.put(c.CLOCK_SLOT_TICK_NETWORK,
                                       Cap(self.events[network], SEND, c.NETWORK_EVENT_CLOCK))

    def tick(self, pd: int, clock: int) -> None:
        """Tell a domain when a second has passed, also while it waits on an endpoint: the
        notification is bound to its thread."""
        domain = self.domains[pd]
        domain.notification = Object("notification", f"{domain.name} ticks")
        self.domains[clock].cspace.put(self.c.CLOCK_SLOT_TICK_SUPERVISOR,
                                       Cap(domain.notification, SEND, self.c.BADGE_TICK))

    def link(self, server: int, network: int, service: int) -> None:
        """Each side can write one page and signal the other. Neither can block the other, and
        the page a request comes from tells the network domain which service it is for."""
        c, near, far = self.c, self.domains[server], self.domains[network]
        request, answer = (Object("frame", f"{near.name}_{what}") for what in ("request", "answer"))
        there = c.NETWORK_LINK_VADDR(service)
        near.map(c.LINK_VADDR, Cap(request, READ_WRITE))
        far.map(there, Cap(request, READ))
        near.map(c.LINK_VADDR + PAGE, Cap(answer, READ))
        far.map(there + PAGE, Cap(answer, READ_WRITE))
        near.cspace.put(c.TOOL_SLOT_NETWORK, Cap(self.events[network], SEND, c.NETWORK_EVENT_LINK(service)))
        far.cspace.put(c.NETWORK_SLOT_WAKE(service), Cap(near.notification, SEND, c.AGENTIC_TOOL_LINK_BADGE))
        near.arguments[LINK] = c.LINK_VADDR
        near.arguments[NETWORK] = c.TOOL_ADDRESS(c.TOOL_SLOT_NETWORK)

    def limit(self, server: int, clock: int, service: int, seconds: int | Setup) -> None:
        """How long a request over a link may take."""
        c, domain = self.c, self.domains[server]
        self.domains[clock].cspace.put(c.CLOCK_SLOT_TICK(service),
                                       Cap(domain.notification, SEND, c.AGENTIC_TOOL_CLOCK_BADGE))
        domain.arguments[SECONDS] = seconds

    def allowed(self, server: int, part: Setup) -> None:
        """The list of what a server's clients may reach."""
        domain = self.domains[server]
        domain.map(self.c.ALLOWED_VADDR, Cap(Object("frame", f"{domain.name}_allowed", part), READ))
        domain.arguments[ALLOWED] = self.c.ALLOWED_VADDR

    def private(self, server: int, settings: Setup) -> None:
        """A page of settings for a server alone. The next one is for seed()."""
        c, domain = self.c, self.domains[server]
        domain.map(c.PRIVATE_VADDR, Cap(Object("frame", f"{domain.name}_settings", settings), READ))
        domain.arguments[PRIVATE] = c.PRIVATE_VADDR

    def seed(self, random: int, server: int, service: int) -> None:
        """A page of random numbers that one domain writes and one server reads."""
        c, domain = self.c, self.domains[server]
        page = Object("frame", f"{domain.name}_seed")
        domain.map(c.PRIVATE_VADDR + PAGE, Cap(page, READ))
        self.domains[random].map(c.SEED_VADDR(service), Cap(page, READ_WRITE))

    def random(self, pd: int, name: str, reports: Object) -> None:
        """The domain that makes the random numbers. It runs before the servers, which have a
        lower priority."""
        c = self.c
        domain = self.domain(pd, name, name, c.PRIORITY_SUPERVISOR, fault=reports)
        domain.cspace.put(c.RANDOM_SLOT_EVENTS, Cap(Object("notification", name), RECEIVE))
        if self.arm:
            page = Object("frame", "random", paddr=c.RANDOM_PADDR)
            domain.map(c.RANDOM_VADDR, Cap(page, READ_WRITE))
