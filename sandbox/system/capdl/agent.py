"""The agent image, as src/boot_agent.c starts it: an agent that a language model drives, the
tools it uses, and the domains for the network and the clock."""

from __future__ import annotations

import struct

from c_constants import Constants
from system import CALL, READ, RECEIVE, SEND, Cap, Monitored, Object, Setup, System, constants

PROGRAMS = ("supervisor-task", "agent-loop", "llm-inference", "web-fetch", "email", "sanitiser",
            "network", "clock", "random")
EVERYTHING = "AGENTIC_LABEL_ALL"
GRANT_SLOTS = 8

# struct task_setup in agentic/task.h: the members, their format and what they start with. The
# harness replaces all of it in the finished image (evaluation/agent_tasks.py).
MAGIC = b"agentic-task-v1"
SECONDS = b"600"  # TASK_REQUEST_SECONDS
FIELDS = (("magic", "16s"), ("request_seconds", "8s"), ("brief.flags", "Q"), ("brief.prompt", "2600s"),
          ("brief.second", "1400s"), ("vault", "1600s"), ("workspace", "1000s"),
          ("may_fetch", "1000s"), ("may_email", "500s"), ("policy", "384s"),
          ("provider", "3720s"), ("web", "3080s"), ("mail", "3592s"))


def _setup() -> tuple[dict[str, Setup], bytes, list[str]]:
    parts, offset = {}, 0
    for name, form in FIELDS:
        length = struct.calcsize(form)
        parts[name] = Setup(offset, length)
        offset += length
    parts["brief"] = Setup(parts["brief.flags"].offset, sum(
        parts[name].length for name, _ in FIELDS if name.startswith("brief.")))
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
        c.TASK_WORKSPACE: store("0"),
        c.TASK_VAULT: store("LABEL_CREDENTIALS"),
        c.TASK_SANITISER: Monitored("AGENTIC_KIND_SANITISER", "0", EVERYTHING, c.TASK_PD_SANITISER),
        c.TASK_SANITISER_BUFFER: buffer("0", c.TASK_PD_SANITISER),
        c.TASK_SANITISER_VAULT_BUFFER: buffer("LABEL_CREDENTIALS", c.TASK_PD_SANITISER),
        c.TASK_BRIEF: store("0"),
        c.TASK_OUTBOX: store("0"),
    }


def _load_agent(system: System, pd: int, name: str, priority: int, reports: Object) -> None:
    c = system.c
    commands = Object("endpoint", f"{name} commands")
    domain = system.domain(pd, name, "agent-loop", priority, fault=reports)
    domain.cspace.put(c.SLOT_REPORTS, Cap(reports, SEND, c.BADGE_REPORT(pd)))
    domain.cspace.put(c.SLOT_COMMANDS, Cap(commands, RECEIVE))
    system.domains[c.TASK_PD_SUPERVISOR].cspace.put(c.SLOT_COMMANDS_TO(pd), Cap(commands, SEND))


def _load_tools(system: System, reports: Object) -> None:
    c, agent = system.c, [system.c.TASK_PD_AGENT]
    for number, name in ((c.TASK_INFERENCE, "llm-inference"), (c.TASK_WEB, "web-fetch"),
                         (c.TASK_EMAIL, "email"), (c.TASK_SANITISER, "sanitiser")):
        system.tool_server(number, name, name, reports)
    for number, vaddr in ((c.TASK_INFERENCE_BUFFER, c.TASK_INFERENCE_VADDR),
                          (c.TASK_WEB_BUFFER, c.TASK_WEB_VADDR),
                          (c.TASK_EMAIL_BUFFER, c.TASK_EMAIL_VADDR),
                          (c.TASK_SANITISER_BUFFER, c.TASK_SANITISER_VADDR),
                          (c.TASK_SANITISER_VAULT_BUFFER, c.TASK_SANITISER_VAULT_VADDR)):
        system.tool_buffer(number, agent, vaddr)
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
    parts, system.setup, system.checks = _setup()
    # The unconstrained agent is the same system without labels, so that nothing taints it and
    # every service admits it.
    system.flags(parts["brief.flags"], "TASK_NO_LABELS")

    reports = Object("endpoint", "reports")
    supervisor = system.domain(c.TASK_PD_SUPERVISOR, "supervisor", "supervisor-task", c.PRIORITY_SUPERVISOR)
    supervisor.cspace.put(c.SLOT_CONTROL, Cap(system.control, CALL, 1))
    supervisor.cspace.put(c.SLOT_REPORTS, Cap(reports, RECEIVE))
    supervisor.map(c.ALLOWED_VADDR, Cap(Object("frame", "policy", parts["policy"]), READ))
    _load_agent(system, c.TASK_PD_AGENT, "agent", c.PRIORITY_AGENT, reports)
    system.accept_grants(c.TASK_PD_AGENT)
    _load_agent(system, c.TASK_PD_PROBE, "probe", c.PRIORITY_AGENT - 1, reports)
    _load_tools(system, reports)

    agent, both = [c.TASK_PD_AGENT], [c.TASK_PD_SUPERVISOR, c.TASK_PD_AGENT]
    system.store(c.TASK_WORKSPACE, both, c.TASK_WORKSPACE_VADDR, parts["workspace"])
    system.store(c.TASK_VAULT, agent, c.TASK_VAULT_VADDR, parts["vault"])
    system.store(c.TASK_BRIEF, both, c.TASK_BRIEF_VADDR, parts["brief"])
    system.store(c.TASK_OUTBOX, both, c.TASK_OUTBOX_VADDR)
    _load_services(system, parts, reports)
    system.reserve_grant_slots(GRANT_SLOTS)
    if not prints:
        system.console(system.monitor, supervisor)
    return system
