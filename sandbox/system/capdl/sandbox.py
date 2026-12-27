"""The sandbox image, as src/boot.c starts it: which domains and objects exist, and what
each domain holds before the monitor takes its first request."""

from __future__ import annotations

from c_constants import Constants
from system import CALL, RECEIVE, SEND, Cap, Monitored, Object, System, constants

PROGRAMS = ("supervisor", "agent", "file-store", "sanitiser", "credential-store", "code-exec")
EVERYTHING = "AGENTIC_LABEL_ALL"


def _objects(c: Constants) -> dict[int, Monitored]:
    """A label on a tool taints whoever is minted `call` on it. These return nothing labelled
    in a reply, so they have none."""

    def buffer(label: str, server: int) -> Monitored:
        return Monitored("AGENTIC_KIND_BUFFER", label, EVERYTHING, server)

    def tool(clearance: str, server: int) -> Monitored:
        return Monitored("AGENTIC_KIND_TOOL", "0", clearance, server)

    return {
        c.OBJECT_SHM: buffer("LABEL_CREDENTIALS", c.PD_FS),
        c.OBJECT_FILES: tool("0", c.PD_FILE_STORE),
        c.OBJECT_IDLE_TOOL: tool("0", c.PD_FS),
        c.OBJECT_SANITISER: Monitored("AGENTIC_KIND_SANITISER", "0", EVERYTHING, c.PD_SANITISER),
        c.OBJECT_VAULT: Monitored("AGENTIC_KIND_STORE", "LABEL_CREDENTIALS", EVERYTHING, None),
        c.OBJECT_WORKSPACE: Monitored("AGENTIC_KIND_STORE", "0", EVERYTHING, None),
        c.OBJECT_FS_BUF_0: buffer("0", c.PD_FILE_STORE),
        c.OBJECT_FS_BUF_1: buffer("0", c.PD_FILE_STORE),
        # Its buffers taint their readers, who still have to be able to call it.
        c.OBJECT_CREDENTIAL_STORE: tool("LABEL_CREDENTIALS", c.PD_CREDENTIAL_STORE),
        c.OBJECT_CRED_BUF_0: buffer("LABEL_CREDENTIALS", c.PD_CREDENTIAL_STORE),
        c.OBJECT_CRED_BUF_1: buffer("LABEL_CREDENTIALS", c.PD_CREDENTIAL_STORE),
        c.OBJECT_SAN_BUF_0: buffer("LABEL_CREDENTIALS", c.PD_SANITISER),
        c.OBJECT_CODE_EXEC: tool("0", c.PD_CODE_EXEC),
        c.OBJECT_EXEC_BUF_0: buffer("0", c.PD_CODE_EXEC),
        c.OBJECT_EXEC_BUF_1: buffer("0", c.PD_CODE_EXEC),
        c.OBJECT_EXEC_BUF_2: buffer("0", c.PD_CODE_EXEC),
    }


def _load_scripted(system: System, reports: Object) -> list[int]:
    """The domains that run the scripted agent. FS does too: it stands in for a server."""
    c = system.c
    names = {
        c.PD_AGENT: "agent",
        c.PD_NEXT_CLIENT: "next client",
        c.PD_NARROW_CLIENT: "narrow client",
        c.PD_SPARE_CLIENT: "spare client",
        c.PD_STORE_CLIENT: "store client",
        c.PD_CRED_CLIENT: "cred client",
        c.PD_FS: "fs",
        **{c.PD_CROWD + i: f"crowd {i}" for i in range(c.CROWD)},
    }
    # The next client is below the others, so that when it runs, they have all blocked. The
    # check relies on this to know that a call has been made.
    priorities = {c.PD_FS: c.AGENTIC_PRIORITY_TOOL, c.PD_NEXT_CLIENT: c.PRIORITY_AGENT - 1}
    supervisor = system.domains[c.PD_SUPERVISOR]
    for pd, name in names.items():
        commands = Object("endpoint", f"{name} commands")
        domain = system.domain(pd, name, "agent", priorities.get(pd, c.PRIORITY_AGENT), fault=reports)
        system.accept_grants(pd)
        domain.cspace.put(c.SLOT_REPORTS, Cap(reports, SEND, c.BADGE_REPORT(pd)))
        domain.cspace.put(c.SLOT_COMMANDS, Cap(commands, RECEIVE))
        supervisor.cspace.put(c.SLOT_COMMANDS_TO(pd), Cap(commands, SEND))
        if pd == c.PD_AGENT or pd >= c.PD_CROWD:
            # For the check to count their capabilities. A real supervisor must not have
            # this, since it would not need the monitor.
            supervisor.cspace.put(c.SLOT_CSPACE_OF(pd), Cap(domain.cspace))
    return list(names)


def _load_tools(system: System, scripted: list[int], reports: Object) -> None:
    c = system.c
    for number, name in ((c.OBJECT_FILES, "file-store"), (c.OBJECT_SANITISER, "sanitiser"),
                         (c.OBJECT_CREDENTIAL_STORE, "credential-store"),
                         (c.OBJECT_CODE_EXEC, "code-exec")):
        system.tool_server(number, name, name, reports)
    for number, vaddr in (
            (c.OBJECT_FS_BUF_0, c.FS_BUF0_VADDR), (c.OBJECT_FS_BUF_1, c.FS_BUF1_VADDR),
            (c.OBJECT_CRED_BUF_0, c.CRED_BUF0_VADDR), (c.OBJECT_CRED_BUF_1, c.CRED_BUF1_VADDR),
            (c.OBJECT_SAN_BUF_0, c.SAN_BUF0_VADDR), (c.OBJECT_EXEC_BUF_0, c.EXEC_BUF0_VADDR),
            (c.OBJECT_EXEC_BUF_1, c.EXEC_BUF1_VADDR), (c.OBJECT_EXEC_BUF_2, c.EXEC_BUF2_VADDR)):
        system.tool_buffer(number, scripted, vaddr)
    system.sink(c.PD_SANITISER, c.PD_FS)
    fs = system.domains[c.PD_FS]
    fs.cspace.put(c.SLOT_SERVE, Cap(system.tool(c.OBJECT_IDLE_TOOL, c.PD_FS), RECEIVE))
    # Fill the send slot of FS's first grant, so that the check can make an install fail
    # after it has filled the call slot.
    fs.cspace.put(c.SLOT_SEND(1), Cap(reports))


def describe(platform: str, prints: bool) -> System:
    """`prints` says whether the kernel does. If not, the monitor and the supervisor get
    the serial port."""
    c = constants()
    objects = _objects(c)
    system = System(c, platform, c.PD_COUNT, [objects[i] for i in range(c.OBJECT_COUNT)])
    reports = Object("endpoint", "reports")
    # Only the supervisor gets the control endpoint. A fault in the supervisor stops it, and
    # a debug kernel prints the fault.
    supervisor = system.domain(c.PD_SUPERVISOR, "supervisor", "supervisor", c.PRIORITY_SUPERVISOR)
    supervisor.cspace.put(c.SLOT_CONTROL, Cap(system.control, CALL, 1))
    supervisor.cspace.put(c.SLOT_REPORTS, Cap(reports, RECEIVE))
    scripted = _load_scripted(system, reports)
    system.buffer(c.OBJECT_SHM, scripted, c.BUFFER_VADDR)
    system.store(c.OBJECT_VAULT, scripted, c.VAULT_VADDR, (0x5EC4E7).to_bytes(8, "little"))
    system.store(c.OBJECT_WORKSPACE, scripted, c.WORKSPACE_VADDR)
    _load_tools(system, scripted, reports)
    system.reserve_grant_slots(c.ENDPOINT_GRANTS)
    if not prints:
        system.console(system.monitor, supervisor)
    return system
