#!/usr/bin/env python3
"""Write the capDL specification of the experiment.

Usage: spec.py ARCH OBJECT_SIZES MONITOR_ELF CLIENT_ELF OUTPUT [--console]

It needs the capDL Python library on PYTHONPATH (projects/capdl/python-capdl-tool).
"""

import argparse
import re
from pathlib import Path

import yaml
from capdl import ELF, Cap, lookup_architecture
from capdl.Allocator import AddressSpaceAllocator, ASIDTableAllocator, ObjectAllocator
from capdl.Object import ObjectType, register_object_sizes

PAGE = 4096
AT_SYSINFO = 32
AT_SEL4_IPC_BUFFER_PTR = 67
HERE = Path(__file__).resolve().parent
HEADERS = [HERE / "src/layout.h", HERE.parents[1] / "sandbox/system/include/agentic/console.h"]
LAYOUT = {
    name: int(value, 0)
    for header in HEADERS
    for name, value in re.findall(r"#define (\w+) (0x[0-9a-f]+|\d+)(?:ul)?\b", header.read_text(encoding="utf-8"))
}


class Program(ELF):
    """A program that several domains can run, each with its own pages."""

    def __init__(self, path: str, domain: str, arch: str):
        super().__init__(path, Path(path).name, arch)  # its name in the loader's archive
        self.domain = domain

    def _safe_name(self) -> str:
        return self.domain  # the library names the pages after this


# With these, the system has as many domains as the sandbox image. They never start.
IDLE_DOMAINS = 13


class System:
    def __init__(self, arch: str):
        self.name = arch
        self.arch = lookup_architecture(arch)
        self.objects = ObjectAllocator()
        self.objects.spec.arch = arch

    def frame(self, name: str, **kwargs):
        return self.objects.alloc(ObjectType.seL4_FrameObject, name=name, size=PAGE, **kwargs)

    def endpoint(self, name: str):
        return self.objects.alloc(ObjectType.seL4_EndpointObject, name=name)

    def process(self, path: str, name: str, priority: int, pages: dict, slots: dict, fault_slot: int | None):
        """A thread with its own address space and CSpace, holding only what is given here."""
        elf = Program(path, name, self.name)
        vspace = self.objects.alloc(self.arch.vspace().object, name=f"{name}_vspace")
        cnode = self.objects.alloc(ObjectType.seL4_CapTableObject, name=f"{name}_cnode", size_bits=LAYOUT["CSPACE_BITS"])
        tcb = self.objects.alloc(ObjectType.seL4_TCBObject, name=f"{name}_tcb")
        space = AddressSpaceAllocator(name, vspace)

        ipc = self.frame(f"{name}_ipc")
        space.add_external_region_with_caps(LAYOUT["IPC_BUFFER_VADDR"], [PAGE], [Cap(ipc, read=True, write=True)])
        for i in range(LAYOUT["STACK_PAGES"]):
            stack = Cap(self.frame(f"{name}_stack_{i}"), read=True, write=True)
            space.add_external_region_with_caps(LAYOUT["STACK_VADDR"] + i * PAGE, [PAGE], [stack])
        for vaddr, cap in pages.items():
            space.add_external_region_with_caps(vaddr, [PAGE], [cap])
        for slot, cap in slots.items():
            cnode[slot] = cap

        self.objects.merge(elf.get_spec(infer_tcb=False, infer_asid=False, pd=vspace, addr_space=space))

        root = Cap(cnode)
        cnode.update_guard_size_caps.append(root)
        tcb["cspace"] = root
        tcb["vspace"] = Cap(vspace)
        tcb["ipc_buffer_slot"] = Cap(ipc, read=True, write=True)
        tcb.ip = elf.get_entry_point()
        tcb.sp = LAYOUT["STACK_VADDR"] + LAYOUT["STACK_PAGES"] * PAGE
        tcb.addr = LAYOUT["IPC_BUFFER_VADDR"]
        tcb.prio = tcb.max_prio = priority
        tcb.fault_ep_slot = fault_slot
        # Four registers, then the stack: no arguments, no environment, the auxiliary vector.
        vector = [AT_SYSINFO, elf.get_symbol_vaddr("sel4_vsyscall"), AT_SEL4_IPC_BUFFER_PTR, tcb.addr, 0, 0]
        tcb.init = [0, 0, 0, 0, 0, 0, 0, *vector]
        return tcb, cnode, vspace


def build(arch: str, monitor: str, client: str, console: bool):
    system = System(arch)
    control, tool, faults = (system.endpoint(name) for name in ("control", "tool", "faults"))
    status, buffer = system.frame("status"), system.frame("buffer")

    client_tcb, client_cnode, client_vspace = system.process(
        client,
        "client",
        100,
        {LAYOUT["STATUS_VADDR"]: Cap(status, read=True, write=True)},
        {
            LAYOUT["CLIENT_CONTROL"]: Cap(control, write=True, grantreply=True, badge=LAYOUT["CLIENT_BADGE"]),
            LAYOUT["CLIENT_FAULTS"]: Cap(faults, write=True, grantreply=True, badge=LAYOUT["FAULT_BADGE"]),
        },
        LAYOUT["CLIENT_FAULTS"],
    )

    pages = {
        LAYOUT["STATUS_VADDR"]: Cap(status, read=True, write=True),
        LAYOUT["BUFFER_VADDR"]: Cap(buffer, read=True, write=True),
    }
    if console:
        pages[LAYOUT["CONSOLE_VADDR"]] = Cap(system.frame("console", paddr=LAYOUT["CONSOLE_PADDR"]), read=True, write=True, cached=False)
    slots = {
        LAYOUT["MONITOR_CONTROL"]: Cap(control, read=True),
        LAYOUT["MONITOR_CLIENT_TCB"]: Cap(client_tcb),
        # No guard, so that the monitor names the client's slots by their numbers alone.
        LAYOUT["MONITOR_CLIENT_CNODE"]: Cap(client_cnode),
        LAYOUT["MONITOR_CLIENT_VSPACE"]: Cap(client_vspace),
        LAYOUT["MONITOR_CLIENT_FRAME"]: Cap(buffer, read=True, write=True),
        LAYOUT["MONITOR_TOOL"]: Cap(tool, read=True, write=True, grant=True, grantreply=True),
        LAYOUT["MONITOR_FAULTS"]: Cap(faults, read=True),
    }
    _, monitor_cnode, _ = system.process(monitor, "monitor", 200, pages, slots, None)
    own = Cap(monitor_cnode)
    monitor_cnode.update_guard_size_caps.append(own)
    monitor_cnode[LAYOUT["MONITOR_CNODE"]] = own

    for i in range(IDLE_DOMAINS):
        tcb, _, _ = system.process(client, f"idle_{i}", 1, {}, {}, None)
        tcb.resume = False
    for cnode in (client_cnode, monitor_cnode):
        cnode.finalise_size(arch=system.arch)
    ASIDTableAllocator().allocate(system.objects.spec)
    return system.objects.spec


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("arch")
    ap.add_argument("object_sizes", type=Path)
    ap.add_argument("monitor")
    ap.add_argument("client")
    ap.add_argument("output", type=Path)
    ap.add_argument("--console", action="store_true", help="give the monitor the serial port, on a kernel that does not print")
    args = ap.parse_args()
    register_object_sizes(yaml.safe_load(args.object_sizes.read_text(encoding="utf-8")))
    spec = build(args.arch, args.monitor, args.client, args.console)
    args.output.write_text(repr(spec), encoding="utf-8")


if __name__ == "__main__":
    main()
