"""The agent image: agents that a language model drives, one for each task, the
tools they use, and the domains for the network and the clock."""

from __future__ import annotations

import struct

from c_constants import Constants
from system import CALL, READ, RECEIVE, SEND, Cap, Domain, Monitored, Object, Setup, System, constants

PROGRAMS = ("supervisor-task", "agent-loop", "llm-inference", "web-fetch", "email", "sanitiser",
            "network", "clock", "random")
EVERYTHING = "AGENTIC_LABEL_ALL"
GRANT_SLOTS = 8
# The agent's program uses less than 3 KB. Its data is not on the stack. There are seven domains
# with this program, and seL4's loader needs two slots or more for each page.
AGENT_STACK_PAGES = 4

# struct task_setup in agentic/task.h: the members, their format and what they start with. The
# harness replaces all of it in the finished image (evaluation/agent_tasks.py).
MAGIC = b"agentic-task-v1"
SECONDS = b"600"  # TASK_REQUEST_SECONDS
TASK_FIELDS = (("brief.flags", "Q"), ("brief.prompt", "2600s"), ("brief.second", "1400s"),
               ("vault", "1600s"), ("workspace", "1000s"))


def fields(tasks: int) -> list[tuple[str, str]]:
    return [("magic", "16s"), ("request_seconds", "8s"),
            *((f"task[{task}].{name}", form) for task in range(tasks) for name, form in TASK_FIELDS),
            ("may_fetch", "1000s"), ("may_email", "500s"), ("rules.policy", f"{384 * tasks}s"),
            ("rules.seconds", "I"),
            ("provider", "3720s"), ("web", "3080s"), ("mail", "3592s")]


def _setup(tasks: int) -> tuple[dict[str, Setup], bytes, list[str]]:
    parts, offset = {}, 0
    for name, form in fields(tasks):
        length = struct.calcsize(form)
        parts[name] = Setup(offset, length)
        offset += length
    for brief in (f"task[{task}].brief" for task in range(tasks)):
        parts[brief] = Setup(parts[f"{brief}.flags"].offset, sum(
            part.length for name, part in parts.items() if name.startswith(f"{brief}.")))
    parts["rules"] = Setup(parts["rules.policy"].offset,
                           parts["rules.policy"].length + parts["rules.seconds"].length)
    checks = [f"offsetof(struct task_setup, {name}) == {part.offset}" for name, part in parts.items()]
    checks.append(f'sizeof(TASK_MAGIC) == {len(MAGIC) + 1}')
    start = MAGIC.ljust(parts["request_seconds"].offset, b"\0") + SECONDS
    return parts, start.ljust(offset, b"\0"), checks


def _objects(c: Constants) -> dict[int, Monitored]:
    """The model, the web and email are external services, which admit no label."""

    def buffer(label: str, server: int) -> Monitored:
        return Monitored("AGENTIC_KIND_BUFFER", label, EVERYTHING, server)

    def store(label: str) -> Monitored:
        return Monitored("AGENTIC_KIND_STORE", label, EVERYTHING, None)

    def service(server: int) -> Monitored:
        return Monitored("AGENTIC_KIND_TOOL", "0", "0", server)

    return {
        c.TASK_INFERENCE: service(c.TASK_PD_INFERENCE),
        c.TASK_WEB: service(c.TASK_PD_WEB),
        c.TASK_EMAIL: service(c.TASK_PD_EMAIL),
        c.TASK_INFERENCE_BUFFER: buffer("0", c.TASK_PD_INFERENCE),
        c.TASK_WEB_BUFFER: buffer("0", c.TASK_PD_WEB),
        c.TASK_EMAIL_BUFFER: buffer("0", c.TASK_PD_EMAIL),
        c.TASK_SANITISER: Monitored("AGENTIC_KIND_SANITISER", "0", EVERYTHING, c.TASK_PD_SANITISER),
        c.TASK_SANITISER_BUFFER: buffer("0", c.TASK_PD_SANITISER),
        c.TASK_SANITISER_VAULT_BUFFER: buffer("LABEL_CREDENTIALS", c.TASK_PD_SANITISER),
        c.TASK_OUTBOX: store("0"),
        **{c.TASK_STORE_OF(number, task): store(label) for task in range(c.TASK_COUNT) for number, label in
           ((c.TASK_WORKSPACE, "0"), (c.TASK_VAULT, "LABEL_CREDENTIALS"), (c.TASK_BRIEF, "0"))},
    }


def _load_agent(system: System, pd: int, name: str) -> None:
    """Each agent has endpoints of its own, so the supervisor chooses whom it listens to."""
    c, supervisor = system.c, system.domains[system.c.TASK_PD_SUPERVISOR]
    commands, reports = Object("endpoint", f"{name} commands"), Object("endpoint", f"{name} reports")
    domain = system.domain(pd, name, "agent-loop", c.PRIORITY_AGENT, fault=reports)
    domain.stack_pages = AGENT_STACK_PAGES
    domain.cspace.put(c.SLOT_REPORTS, Cap(reports, SEND, c.BADGE_REPORT(pd)))
    domain.cspace.put(c.SLOT_COMMANDS, Cap(commands, RECEIVE))
    supervisor.cspace.put(c.SLOT_COMMANDS_TO(pd), Cap(commands, SEND))
    supervisor.cspace.put(c.TASK_SLOT_REPORTS_OF(pd), Cap(reports, RECEIVE))


def _load_supervisor(system: System, policy: Setup, faults: Object) -> Domain:
    c = system.c
    supervisor = system.domain(c.TASK_PD_SUPERVISOR, "supervisor", "supervisor-task", c.PRIORITY_SUPERVISOR)
    supervisor.cspace.put(c.SLOT_CONTROL, Cap(system.control, CALL, 1))
    supervisor.cspace.put(c.SLOT_REPORTS, Cap(faults, RECEIVE))
    supervisor.notification = Object("notification", "supervisor events")
    supervisor.cspace.put(c.TASK_SLOT_EVENTS, Cap(supervisor.notification, RECEIVE))
    supervisor.map(c.ALLOWED_VADDR, Cap(Object("frame", "policy", policy), READ))
    return supervisor


def _load_probe(system: System, faults: Object) -> None:
    """It has the priority of the agents, so one that computes for ever cannot keep it from its turn."""
    c, signal = system.c, Object("notification", "probe turns")
    domain = system.domain(c.TASK_PD_PROBE, "probe", "agent-loop", c.PRIORITY_AGENT, fault=faults)
    domain.stack_pages = AGENT_STACK_PAGES
    events = system.domains[c.TASK_PD_SUPERVISOR].notification
    domain.cspace.put(c.SLOT_REPORTS, Cap(events, SEND, c.TASK_EVENT_TURNS))
    domain.cspace.put(c.SLOT_COMMANDS, Cap(signal, RECEIVE))
    system.domains[c.TASK_PD_SUPERVISOR].cspace.put(c.SLOT_COMMANDS_TO(c.TASK_PD_PROBE),
                                                    Cap(signal, SEND, c.TASK_BADGE_PROBE))


def agents(c: Constants) -> list[int]:
    """The domain of each task, in order."""
    return [c.TASK_PD_AGENT + task for task in range(c.TASK_COUNT)]


def _load_stores(system: System, parts: dict[str, Setup]) -> None:
    """Each task has a workspace, a vault and a brief that no other agent can be given."""
    c = system.c

    def read_by_supervisor(number: int) -> dict[int, int]:
        return {c.TASK_PD_SUPERVISOR: c.TASK_READ_VADDR(number)}

    for task, agent in enumerate(agents(c)):
        workspace, vault, brief = (c.TASK_STORE_OF(store, task) for store in
                                   (c.TASK_WORKSPACE, c.TASK_VAULT, c.TASK_BRIEF))
        system.store(workspace, [agent], c.TASK_WORKSPACE_VADDR, parts[f"task[{task}].workspace"],
                     read_by_supervisor(workspace))
        system.store(vault, [agent], c.TASK_VAULT_VADDR, parts[f"task[{task}].vault"])
        system.store(brief, [agent], c.TASK_BRIEF_VADDR, parts[f"task[{task}].brief"],
                     read_by_supervisor(brief))
    # Without labels there is one task, so no other agent needs this.
    system.store(c.TASK_OUTBOX, [c.TASK_PD_AGENT], c.TASK_OUTBOX_VADDR,
                 elsewhere=read_by_supervisor(c.TASK_OUTBOX))


def _load_tools(system: System, reports: Object) -> None:
    c = system.c
    for number, name in ((c.TASK_INFERENCE, "llm-inference"), (c.TASK_WEB, "web-fetch"),
                         (c.TASK_EMAIL, "email"), (c.TASK_SANITISER, "sanitiser")):
        system.tool_server(number, name, name, reports)
    for number, vaddr in ((c.TASK_INFERENCE_BUFFER, c.TASK_INFERENCE_VADDR),
                          (c.TASK_WEB_BUFFER, c.TASK_WEB_VADDR),
                          (c.TASK_EMAIL_BUFFER, c.TASK_EMAIL_VADDR),
                          (c.TASK_SANITISER_BUFFER, c.TASK_SANITISER_VADDR),
                          (c.TASK_SANITISER_VAULT_BUFFER, c.TASK_SANITISER_VAULT_VADDR)):
        system.tool_buffer(number, agents(c), vaddr)
    system.sink(c.TASK_PD_SANITISER, c.TASK_PD_SUPERVISOR)


def _load_services(system: System, parts: dict[str, Setup], reports: Object) -> None:
    """The domains that reach the outside, and how the tools reach them."""
    c = system.c
    links = ((c.TASK_PD_INFERENCE, c.AGENTIC_LINK_INFERENCE), (c.TASK_PD_WEB, c.AGENTIC_LINK_WEB),
             (c.TASK_PD_EMAIL, c.AGENTIC_LINK_EMAIL))
    system.network(c.TASK_PD_NETWORK, "network", reports)
    system.random(c.TASK_PD_RANDOM, "random", reports)
    for (server, service), settings in zip(links, ("provider", "web", "mail")):
        system.private(server, parts[settings])
        system.seed(c.TASK_PD_RANDOM, server, service)
    system.clock(c.TASK_PD_CLOCK, "clock", reports)
    system.ticks(c.TASK_PD_NETWORK, c.TASK_PD_CLOCK)
    system.domains[c.TASK_PD_CLOCK].cspace.put(c.CLOCK_SLOT_TICK_SUPERVISOR, Cap(
        system.domains[c.TASK_PD_SUPERVISOR].notification, SEND, c.TASK_EVENT_TICK))
    for server, service in links:
        system.link(server, c.TASK_PD_NETWORK, service)
        system.limit(server, c.TASK_PD_CLOCK, service, parts["request_seconds"])
    system.allowed(c.TASK_PD_WEB, parts["may_fetch"])
    system.allowed(c.TASK_PD_EMAIL, parts["may_email"])


def describe(platform: str, prints: bool) -> System:
    """`prints` says whether the kernel does. If not, the monitor and the supervisor get
    the serial port of the console."""
    c = constants()
    objects = _objects(c)
    system = System(c, platform, c.TASK_PD_COUNT, [objects[i] for i in range(c.TASK_OBJECT_COUNT)])
    parts, system.setup, system.checks = _setup(c.TASK_COUNT)
    # The unconstrained agent is the same system without labels, so that nothing taints it and
    # every service admits it.
    system.flags(parts["task[0].brief.flags"], "TASK_NO_LABELS")

    faults = Object("endpoint", "faults")  # of every domain but the agents
    supervisor = _load_supervisor(system, parts["rules"], faults)
    for number, agent in enumerate(agents(c), 1):
        _load_agent(system, agent, f"agent {number}")
        system.accept_grants(agent)
    _load_probe(system, faults)
    _load_tools(system, faults)

    _load_stores(system, parts)
    _load_services(system, parts, faults)
    system.reserve_grant_slots(GRANT_SLOTS)
    if not prints:
        system.console(system.monitor, supervisor)
    return system
