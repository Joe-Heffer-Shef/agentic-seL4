"""The images that measure the monitor (benchmarks/sandbox/sel4): a driver in the supervisor's
place, clients, and one tool. The one that measures revocation has a monitor with higher
limits, and is described from the headers that have them."""

from __future__ import annotations

from pathlib import Path

from system import CALL, RECEIVE, SANDBOX, Cap, Monitored, Object, System, constants

HEADER = SANDBOX.parent / "benchmarks/sandbox/sel4/bench.h"
PROGRAMS = ("driver", "client", "tool")
# Endpoint capabilities live at once: the client's, and up to 1000 of the other clients.
GRANT_SLOTS = 1
GRANT_SLOTS_HIGH = 1001


def describe(platform: str, prints: bool, limits: Path | None = None) -> System:
    """`limits` has the headers with other limits, if there are any (CMakeLists.txt)."""
    if platform != "bcm2711":
        raise ValueError("the benchmarks read counters that only the Raspberry Pi 4 has")
    high = limits is not None and any(limits.iterdir())
    c = constants(HEADER, copies=limits)
    server = c.BENCH_PD_TOOL
    system = System(c, platform, c.BENCH_PD_COUNT, [
        Monitored("AGENTIC_KIND_TOOL", "0", "0", server),
        Monitored("AGENTIC_KIND_BUFFER", "0", "AGENTIC_LABEL_ALL", server),
    ], monitor_bits=11 if high else 10)
    reports = Object("endpoint", "reports")
    driver = system.domain(c.BENCH_PD_DRIVER, "driver", "driver", c.PRIORITY_SUPERVISOR)
    driver.cspace.put(c.SLOT_CONTROL, Cap(system.control, CALL, 1))
    driver.cspace.put(c.SLOT_REPORTS, Cap(reports, RECEIVE))
    system.serial_port(driver, c.BENCH_SLOT_UART)
    for pd in range(c.BENCH_PD_CLIENT, server):
        system.follower(pd, f"client_{pd}", "client", c.PRIORITY_AGENT, reports, driver)
        system.accept_grants(pd)
    system.tool_server(c.BENCH_TOOL, "tool", "tool", reports)
    endpoint = system.domains[server].cspace.slots[c.TOOL_SLOT_ENDPOINT].to
    driver.cspace.put(c.BENCH_SLOT_TOOL, Cap(endpoint, CALL, c.BENCH_BADGE_DRIVER))
    system.tool_buffer(c.BENCH_BUFFER, [c.BENCH_PD_CLIENT], c.BUFFER_VADDR)
    system.reserve_grant_slots(GRANT_SLOTS_HIGH if high else GRANT_SLOTS)
    if not prints:
        system.console(system.monitor)
    system.headers.append(HEADER.name)
    return system
