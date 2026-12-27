"""The scenario image (evaluation/sel4): a driver that the host talks to, domains that
follow a script, and tool servers.

One image runs every scenario, so its domains and capabilities are always the same, and a
scenario leaves some of them unused. What a scenario decides is in the image's setup: each
object's labels and server, where the server has it, and what the stores hold. The harness
(evaluation/sel4_qemu.py) describes the scenario's system here too, and puts that setup in
the finished image.
"""

from __future__ import annotations

import struct
from dataclasses import dataclass, field

from c_constants import Constants
from system import (BUFFER_COUNT, CALL, FLAGS_VADDR, PAGE, READ_WRITE, RECEIVE, SANDBOX, SEND, Cap,
                    Domain, Monitored, Object, Ports, Setup, System, Window, constants)

HEADER = SANDBOX.parent / "evaluation/sel4/scenario.h"
# The programs of the servers after the scripted ones, in the order of scenario.h.
SERVERS = ("sanitiser", "file-store", "credential-store", "code-exec", "llm-inference",
           "web-fetch", "email")
PROGRAMS = ("driver", "domain", "tool", *SERVERS)
GRANT_SLOTS = 32
MAGIC = b"agentic-scenario"
COUNT_TEXT = 8  # bytes for a tool's argument, which is text
PAYLOAD_BYTES = 512
EVERYTHING = 2**64 - 1
NO_SERVER = 2**32 - 1

# The members of struct agentic_start_object and struct agentic_start_window.
OBJECT = (("kind", "I4x"), ("label", "Q"), ("clearance", "Q"), ("server", "I"),
          ("badge_first", "I"), ("badge_last", "I4x"), ("endpoint", "Q"), ("signal", "Q"),
          ("box", "Q"), ("view", "Q"))
WINDOW = (("object", "I"), ("domain", "I"), ("frame", "Q"), ("vspace", "Q"), ("vaddr", "Q"),
          ("for_server", "?7x"))


@dataclass(frozen=True)
class Labels:
    """What an object holds, and what a domain that uses it may have read, as bits."""

    label: int = 0
    clearance: int = 0


@dataclass(frozen=True)
class Buffer(Labels):
    server: int = 0  # a domain


@dataclass(frozen=True)
class Store(Labels):
    contents: bytes = b""


@dataclass(frozen=True)
class Scenario:
    """The part of the image that a scenario uses. The rest has no label and admits none."""

    tools: dict[int, Labels] = field(default_factory=dict)
    # The label of the buffer that a tool shares with its client, if it does.
    shared: dict[int, int] = field(default_factory=dict)
    buffers: tuple[Buffer, ...] = ()
    stores: tuple[Store, ...] = ()


def _layout(members: tuple[tuple[str, str], ...]) -> struct.Struct:
    return struct.Struct("<" + "".join(form for _, form in members))


def _checks(name: str, members: tuple[tuple[str, str], ...]) -> list[str]:
    checks, before = [f"sizeof(struct {name}) == {_layout(members).size}"], "<"
    for member, form in members:
        checks.append(f"offsetof(struct {name}, {member}) == {struct.calcsize(before)}")
        before += form
    return checks


class _Parts:
    """Where each part of the setup is."""

    def __init__(self, c: Constants) -> None:
        self.memory = c.SCENARIO_TOOLS  # the first object that is not a tool
        self.stores = self.memory + c.SCENARIO_BUFFERS
        self.shared = self.stores + c.SCENARIO_STORES
        self.object_count = self.shared + c.SCENARIO_TOOLS
        # Every scripted domain can have any memory. A scripted tool has its buffers through
        # the monitor as well, because which ones they are is up to the scenario.
        self.window_count = ((self.object_count - self.memory) * c.SCENARIO_DOMAINS
                             + c.SCENARIO_SCRIPTED * (c.SCENARIO_BUFFERS + 1))
        self.objects = len(MAGIC)
        self.windows = self.objects + self.object_count * _layout(OBJECT).size
        self.buffer_counts = self.windows + self.window_count * _layout(WINDOW).size
        self.contents = self.buffer_counts + c.SCENARIO_SCRIPTED * COUNT_TEXT
        self.length = self.contents + c.SCENARIO_STORES * PAYLOAD_BYTES

    def pages(self) -> int:
        """That the monitor has to see."""
        return -(-self.buffer_counts // PAGE)


def _tool_buffers(c: Constants, scenario: Scenario, pd: int) -> list[int]:
    """The objects that a scripted tool answers through, in the order that badges select them."""
    first = c.SCENARIO_TOOLS
    own = [first + n for n, buffer in enumerate(scenario.buffers) if buffer.server == pd]
    tool = pd - c.PD_FIRST_TOOL
    if tool in scenario.shared:
        if own:
            raise ValueError(f"tool {tool} has two kinds of buffer")
        return [first + c.SCENARIO_BUFFERS + c.SCENARIO_STORES + tool]
    return own


def _objects(c: Constants, scenario: Scenario) -> list[Monitored]:
    def filled(given: tuple, count: int, empty) -> list:
        if len(given) > count:
            raise ValueError(f"the image has no room for {len(given)} of these")
        return [*given, *[empty] * (count - len(given))]

    objects = []
    for tool in range(c.SCENARIO_TOOLS):
        labels = scenario.tools.get(tool, Labels())
        kind = "AGENTIC_KIND_SANITISER" if tool == c.SERVER_SANITISER else "AGENTIC_KIND_TOOL"
        objects.append(Monitored(kind, str(labels.label), str(labels.clearance), c.PD_FIRST_TOOL + tool))
    # The driver has no buffer, so one that it "serves" is mapped for nobody.
    for buffer in filled(scenario.buffers, c.SCENARIO_BUFFERS, Buffer(server=c.PD_DRIVER)):
        objects.append(Monitored("AGENTIC_KIND_BUFFER", str(buffer.label), str(buffer.clearance),
                                 buffer.server))
    for store in filled(scenario.stores, c.SCENARIO_STORES, Store()):
        objects.append(Monitored("AGENTIC_KIND_STORE", str(store.label), str(store.clearance), None))
    for tool in range(c.SCENARIO_TOOLS):
        unused = tool < c.SCENARIO_SCRIPTED and tool not in scenario.shared
        objects.append(Monitored("AGENTIC_KIND_BUFFER", str(scenario.shared.get(tool, 0)),
                                 str(EVERYTHING),
                                 c.PD_DRIVER if unused else c.PD_FIRST_TOOL + tool))
    return objects


def _load_driver(system: System, reports: Object) -> Domain:
    c = system.c
    driver = system.domain(c.PD_DRIVER, "driver", "driver", c.PRIORITY_SUPERVISOR)
    driver.cspace.put(c.SLOT_CONTROL, Cap(system.control, CALL, 1))
    driver.cspace.put(c.SLOT_REPORTS, Cap(reports, RECEIVE))
    # It looks at links only when the host says so, and never waits for this.
    system.events[c.PD_DRIVER] = Object("notification", "driver")
    if system.arm:
        driver.map(c.UART_VADDR, Cap(Object("frame", "uart", paddr=c.UART_PADDR), READ_WRITE))
    else:
        ports = Ports("ports", "uart", first=c.UART_FIRST_PORT, last=c.UART_FIRST_PORT + 7)
        driver.cspace.put(c.SLOT_UART, Cap(ports))
    return driver


def _load_scripted(system: System, reports: Object) -> None:
    c, driver = system.c, system.domains[system.c.PD_DRIVER]
    for pd in range(c.PD_FIRST, c.PD_PROBE + 1):
        name = "probe" if pd == c.PD_PROBE else f"scripted_{pd}"
        commands = Object("endpoint", f"{name} commands")
        domain = system.domain(pd, name, "domain", c.PRIORITY_AGENT - (pd == c.PD_PROBE), fault=reports)
        domain.cspace.put(c.SLOT_REPORTS, Cap(reports, SEND, c.BADGE_REPORT(pd)))
        domain.cspace.put(c.SLOT_COMMANDS, Cap(commands, RECEIVE))
        driver.cspace.put(c.SLOT_COMMANDS_TO(pd), Cap(commands, SEND))
        if pd != c.PD_PROBE:
            system.accept_grants(pd)
            # Test equipment only: the driver steps a domain over a fault, and counts its
            # capabilities.
            driver.cspace.put(c.SLOT_TCB(pd), Cap(domain.thread))
            driver.cspace.put(c.SLOT_CSPACE(pd), Cap(domain.cspace))


def _load_oracle(system: System, tool: int, networked: bool) -> None:
    """Where an external tool writes what it receives, for the host to see (scenario.h). The
    driver is at the far end of a networked tool's link, so it does this for that tool."""
    c = system.c
    holder = system.domains[c.PD_DRIVER if networked else c.PD_FIRST_TOOL + tool]
    if system.arm:
        page = Object("frame", f"oracle_{tool}", paddr=c.SINK_PADDR(tool))
        holder.map(c.DRIVER_SINK_VADDR(tool) if networked else c.SINK_PAGE_VADDR, Cap(page, READ_WRITE))
    else:
        port = c.SINK_PORT(tool)
        holder.cspace.put(c.SLOT_SINK(tool) if networked else c.TOOL_SLOT_SINK,
                          Cap(Ports("ports", f"oracle_{tool}", first=port, last=port)))


def _load_tools(system: System, parts: _Parts, reports: Object) -> None:
    c, driver = system.c, system.domains[system.c.PD_DRIVER]
    for tool in range(c.SCENARIO_TOOLS):
        pd, scripted = c.PD_FIRST_TOOL + tool, tool < c.SCENARIO_SCRIPTED
        program = "tool" if scripted else SERVERS[tool - c.SCENARIO_SCRIPTED]
        system.tool_server(tool, f"tool_{tool}" if scripted else program, program, reports)
        endpoint = system.domains[pd].cspace.slots[c.TOOL_SLOT_ENDPOINT].to
        driver.cspace.put(c.SLOT_TOOL(tool), Cap(endpoint, CALL, c.BADGE_DRIVER))
        networked = tool >= c.SERVER_LLM_INFERENCE
        if networked:
            system.link(pd, c.PD_DRIVER, tool - c.SERVER_LLM_INFERENCE)
        if scripted or networked:
            _load_oracle(system, tool, networked)
        if scripted:
            system.domains[pd].arguments[BUFFER_COUNT] = Setup(parts.buffer_counts + tool * COUNT_TEXT,
                                                               COUNT_TEXT)
    system.sink(c.PD_FIRST_TOOL + c.SERVER_SANITISER, c.PD_DRIVER)


def _load_memory(system: System, parts: _Parts, scenario: Scenario) -> None:
    """In the order of the object numbers in scenario.h."""
    c = system.c
    clients = list(range(c.PD_FIRST, c.PD_PROBE))
    scripted_tools = [c.PD_FIRST_TOOL + tool for tool in range(c.SCENARIO_SCRIPTED)]
    # All of them, so that the compiler checks the numbers for any scenario.
    badges = [system.badges(index) for index in range(c.SCENARIO_BUFFERS)]
    for pd in scripted_tools:
        system.domains[pd].windows += [c.TOOL_BUFFERS_VADDR + n * PAGE for n in range(c.SCENARIO_BUFFERS)]

    for number in range(parts.memory, parts.object_count):
        vaddr = c.SCENARIO_MEMORY_VADDR(number - parts.memory)
        tool = number - parts.shared
        if parts.stores <= number < parts.shared:
            contents = parts.contents + (number - parts.stores) * PAYLOAD_BYTES
            system.store(number, clients, vaddr, Setup(contents, PAYLOAD_BYTES))
            continue
        if tool >= c.SCENARIO_SCRIPTED:
            system.tool_buffer(number, clients, vaddr)
            continue
        frame = system.buffer(number, clients, vaddr)
        for pd in scripted_tools if tool < 0 else [c.PD_FIRST_TOOL + tool]:
            own = _tool_buffers(c, scenario, pd)
            index = own.index(number) if number in own else 0
            if number in own:
                system.objects[number].badges = badges[index]
            system.window(number, frame, pd, c.TOOL_BUFFERS_VADDR + index * PAGE)


def _setup(system: System, parts: _Parts, scenario: Scenario) -> bytes:
    c = system.c

    def object_row(o: Monitored) -> tuple:
        kind = {name: getattr(c, name) for name in (
            "AGENTIC_KIND_TOOL", "AGENTIC_KIND_SANITISER", "AGENTIC_KIND_BUFFER", "AGENTIC_KIND_STORE")}[o.kind]
        server = NO_SERVER if o.server is None else o.server
        return (kind, int(o.label), int(o.clearance), server, *o.badges, o.endpoint, o.signal, o.box, o.view)

    def window_row(w: Window) -> tuple:
        return w.object, w.domain, w.frame, w.vspace, w.vaddr, w.for_server

    counts = [len(_tool_buffers(c, scenario, c.PD_FIRST_TOOL + tool)) for tool in range(c.SCENARIO_SCRIPTED)]
    contents = [store.contents for store in scenario.stores]
    if any(len(text) >= PAYLOAD_BYTES for text in contents):
        raise ValueError("the contents of a store are too long")
    contents += [b""] * (c.SCENARIO_STORES - len(contents))
    setup = b"".join((
        MAGIC,
        *(_layout(OBJECT).pack(*object_row(o)) for o in system.objects),
        *(_layout(WINDOW).pack(*window_row(w)) for w in system.windows),
        *(str(count).encode().ljust(COUNT_TEXT, b"\0") for count in counts),
        *(text.ljust(PAYLOAD_BYTES, b"\0") for text in contents)))
    if len(system.windows) != parts.window_count or len(setup) != parts.length:
        raise ValueError("the setup does not have the length that the image expects")
    return setup


def describe(platform: str, prints: bool, scenario: Scenario = Scenario()) -> System:
    """`prints` says whether the kernel does. If not, the monitor and the driver get the
    serial port of the console. Only the setup depends on the scenario."""
    c = constants(HEADER)
    parts = _Parts(c)
    system = System(c, platform, c.PD_TOTAL, _objects(c, scenario))
    reports = Object("endpoint", "reports")
    driver = _load_driver(system, reports)
    _load_scripted(system, reports)
    _load_tools(system, parts, reports)
    _load_memory(system, parts, scenario)
    system.rows = (FLAGS_VADDR + parts.objects, FLAGS_VADDR + parts.windows)
    for page in range(parts.pages()):
        system.monitor.map(FLAGS_VADDR + page * PAGE,
                           Cap(Object("frame", f"setup_{page}", Setup(page * PAGE, PAGE)), "R"))
    system.reserve_grant_slots(GRANT_SLOTS)
    if not prints:
        system.console(system.monitor, driver)
    system.setup = _setup(system, parts, scenario)
    system.checks = [*_checks("agentic_start_object", OBJECT), *_checks("agentic_start_window", WINDOW),
                     f"PAYLOAD_BYTES == {PAYLOAD_BYTES}", f"AGENTIC_LABEL_ALL == {EVERYTHING}ul",
                     f"AGENTIC_NO_SERVER == {NO_SERVER}u"]
    system.headers.append(HEADER.name)
    return system


def set_up(image: bytes, platform: str, prints: bool, scenario: Scenario) -> bytes:
    """The image with a scenario's setup in place of the one that it was built with."""
    built, wanted = (describe(platform, prints, s).setup for s in (Scenario(), scenario))
    if image.count(built) != 1:
        raise ValueError("the image was not built from this description")
    return image.replace(built, wanted)
