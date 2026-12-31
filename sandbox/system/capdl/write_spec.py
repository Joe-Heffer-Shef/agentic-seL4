#!/usr/bin/env python3
"""Write what the capDL loader needs to start an image, from its description.

Usage: write_spec.py IMAGE PLATFORM tables PROGRAMS OUTPUT.c [--console]
       write_spec.py IMAGE PLATFORM spec ARCH OBJECT_SIZES PROGRAMS OUTPUT.cdl PAGES
                     [--console] [--plain-cspaces]

IMAGE is sandbox (sandbox.py), agent (agent.py), scenario (scenario.py) or benchmark
(benchmark.py). For the last, --limits is a directory with headers that replace the usual ones.

`tables` is what the monitor is told about its own capabilities (agentic/start.h). It comes
first, because the monitor's program contains it, and after the other programs. `spec` is the specification, and the
contents of the pages that do not come from a program. PROGRAMS is the directory with the
programs. It needs the capDL library on PYTHONPATH (projects/capdl/python-capdl-tool).
"""

from __future__ import annotations

import argparse
import re
import struct
from pathlib import Path

import agent
import benchmark
import sandbox
import scenario
from system import (FLAGS_VADDR, HEADERS, PAGE, WORD_BITS, Cap, CNode, Domain, Interrupt, Object,
                    Ports, Setup, System)

IMAGES = {"sandbox": sandbox, "agent": agent, "scenario": scenario, "benchmark": benchmark}

# Every domain has these at the same addresses, clear of its program and of what
# agentic/system.h places.
IPC_BUFFER_VADDR = 0x10000000
STACK_TOP = 0x10020000
MOST_STACK_PAGES = 30  # so that nothing is mapped between them and the IPC buffer's page

# The auxiliary vector, which tells a program's C library how to make system calls, and
# where its IPC buffer and ELF headers are (sel4runtime, include/sel4runtime/auxv.h).
AT_NULL = 0
AT_SYSINFO = 32
AT_SEL4_IPC_BUFFER_PTR = 67
AT_PHDR, AT_PHENT, AT_PHNUM = 3, 4, 5
PROGRAM_HEADER = 56  # the size of one, in a 64-bit file


# ----------------------------------------------------------------------------
# The monitor's tables
# ----------------------------------------------------------------------------

def _rows(kind: str, name: str, rows: list[str]) -> str:
    return f"static const struct agentic_{kind} {name}[] = {{\n" + "".join(
        f"    {{{row}}},\n" for row in rows) + "};\n"


def entry_point(program: Path) -> int:
    """Where a 64-bit little-endian ELF file starts (e_entry in its header)."""
    with program.open("rb") as file:
        header = file.read(32)
    if header[:6] != b"\x7fELF\2\1":
        raise ValueError(f"{program} is not a program for this kernel")
    return struct.unpack_from("<Q", header, 24)[0]


def tables(system: System, entries: dict[str, int]) -> str:
    """`entries` has the entry point of each program."""
    c = system.c
    domains = [f"{thread}, {cnode}, {entries[domain.program]:#x}" for thread, cnode, domain
               in zip(system.threads, system.cnodes, system.domains)]
    setups = [", ".join((o.kind, o.label, o.clearance,
                         "AGENTIC_NO_SERVER" if o.server is None else str(o.server),
                         str(o.badges[0]), str(o.badges[1]))) for o in system.objects]
    objects = [f"{o.endpoint}, {o.signal}, {o.box:#x}, {o.view:#x}" for o in system.objects]
    windows = [f"{w.object}, {w.domain}, {w.frame}, {w.vspace}, {w.vaddr:#x}, {str(w.for_server).lower()}"
               for w in system.windows]
    arrays = {"setups": _rows("object_setup", "setups", setups),
              "windows": _rows("start_window", "windows", windows)}
    where = {name: name for name in arrays}
    if system.rows is not None:
        arrays = {}
        where = {name: f"(const struct agentic_{kind} *){at:#x}ul" for name, kind, at
                 in zip(where, ("object_setup", "start_window"), system.rows)}
    first, count = system.grant_slots
    summary = {
        "domain_count": len(domains), "object_count": len(objects), "window_count": len(windows),
        "control": system.control_slot, "first_grant_slot": first, "grant_slot_count": count,
        "flags": f"{FLAGS_VADDR if system.setup and not system.rows else 0:#x}", "no_labels": system.no_labels,
        "slots": 1 << system.monitor.cspace.bits, "held": system.held(),
    }
    checks = [f'_Static_assert({check}, "setup");' for check in system.checks]
    checks += [f'_Static_assert({name} == {value}ul, "{name}");' for name, value in c.used.items()]
    headers = [f"#include <agentic/{path.name}>" for path in HEADERS]
    return "\n".join((
        "/* Written by sandbox/system/capdl/write_spec.py. */", "",
        "#include <stddef.h>", "",
        *sorted([*headers, "#include <agentic/start.h>"]), "",
        *(f'#include "{name}"\n' for name in system.headers),
        "/* The headers mean the same to the compiler as to the script that read them. */",
        *checks, "",
        _rows("start_domain", "domains", domains), _rows("start_object", "objects", objects),
        *arrays.values(),
        "const struct agentic_start agentic_start = {",
        "    .domains = domains,", "    .objects = objects,",
        *(f"    .{name} = {value}," for name, value in where.items()),
        *(f"    .{name} = {value}," for name, value in summary.items()), "};", ""))


# ----------------------------------------------------------------------------
# The specification
# ----------------------------------------------------------------------------

def program_headers(elf: bytes) -> bytes:
    """The program headers of a 64-bit ELF file."""
    offset, = struct.unpack_from("<Q", elf, 0x20)
    size, count = struct.unpack_from("<HH", elf, 0x36)
    if elf[:5] != b"\x7fELF\x02" or size != PROGRAM_HEADER:
        raise ValueError("not a 64-bit ELF file")
    return elf[offset:offset + size * count]


def first_stack_page(top: int, arguments: list[int | Setup], vector: list[int],
                     headers: bytes = b"") -> tuple[bytes, int, dict[int, Setup]]:
    """The last page of a stack as a program expects it: the number of arguments, pointers to
    them, no environment, and the auxiliary vector. Returns it with the stack pointer, and
    where a part of the setup is to go. That has to be text that ends with a zero byte.

    The C runtime learns from the program headers how much room the thread's own variables
    need. Without them it leaves none, and on x86-64 the pointer to the IPC buffer then lies
    in some other variable of the program."""
    strings = [bytes(a.length) if isinstance(a, Setup) else str(a).encode() + b"\0"
               for a in arguments]
    text = b"".join(strings)
    pointers, at = [], top - len(text)
    for string in strings:
        pointers.append(at)
        at += len(string)
    headers_at = (top - len(text) - len(headers)) & ~15
    if headers:
        vector = [*vector, AT_PHDR, headers_at, AT_PHENT, PROGRAM_HEADER,
                  AT_PHNUM, len(headers) // PROGRAM_HEADER]
    words = [len(arguments), *pointers, 0, 0, *vector, AT_NULL, 0]
    pointer = (headers_at - 8 * len(words)) & ~15
    page = bytearray(PAGE)
    if pointer < top - PAGE:
        raise ValueError("the arguments do not fit on one page")
    offset = pointer - (top - PAGE)
    page[offset:offset + 8 * len(words)] = struct.pack(f"<{len(words)}Q", *words)
    page[headers_at - (top - PAGE):headers_at - (top - PAGE) + len(headers)] = headers
    page[PAGE - len(text):] = text
    parts = {at - (top - PAGE): argument for at, argument in zip(pointers, arguments)
             if isinstance(argument, Setup)}
    return bytes(page), pointer, parts


class Writer:
    """Turns a :class:`System` into the objects of the capDL """

    def __init__(self, system: System, arch: str, programs: Path, pages_name: str) -> None:
        import capdl
        from capdl.Allocator import ObjectAllocator
        from capdl.Object import ObjectType

        self.capdl, self.types = capdl, ObjectType
        self.system, self.programs, self.pages_name = system, programs, pages_name
        self.arch_name, self.arch = arch, capdl.lookup_architecture(arch)
        self.allocator = ObjectAllocator()
        self.allocator.spec.arch = arch
        self.made: dict[Object, object] = {}
        self.pages = bytearray(system.setup)

    def _new(self, kind: str, name: str, **settings):
        types = self.types
        name = re.sub(r"\W", "_", name)
        if kind == "thread" and name != "monitor":
            # The loader starts threads in the order of their names, and the monitor is to be
            # last. It then waits for its first request once every domain has been started.
            name = f"domain_{name}"
        if kind == "vspace":
            return self.allocator.alloc(self.arch.vspace().object, name=f"{name}_vspace")
        object_type, suffix = {
            "endpoint": (types.seL4_EndpointObject, "ep"),
            "notification": (types.seL4_NotificationObject, "notification"),
            "frame": (types.seL4_FrameObject, "frame"),
            "cnode": (types.seL4_CapTableObject, "cnode"),
            "thread": (types.seL4_TCBObject, "tcb"),
        }[kind]
        return self.allocator.alloc(object_type, name=f"{name}_{suffix}", **settings)

    def _fill(self, at: int, part: Setup) -> str:
        """Fill a page from the start of the file, where the setup is, or from a page in it."""
        return f'{at} {part.length} CDL_FrameFill_FileData "{self.pages_name}" {part.offset}'

    def _contents(self, data: bytes | Setup) -> list[str]:
        if isinstance(data, Setup):
            return [self._fill(0, data)]
        if not data:
            return []
        offset = len(self.pages)
        self.pages += data.ljust(PAGE, b"\0")
        return [self._fill(0, Setup(offset, PAGE))]

    def _device(self, described: Interrupt | Ports):
        """A device's interrupt or I/O ports, for which the kernel has no object."""
        from capdl.Object import ARMIRQ, IOAPICIRQ, ARMIRQMode, IOPorts

        name = described.name
        if isinstance(described, Ports):
            made = IOPorts(f"{name}_ports", described.first, described.last + 1)
        elif self.system.arm:
            made = ARMIRQ(f"{name}_irq", described.line, ARMIRQMode.seL4_ARM_IRQ_LEVEL)
        else:
            # An ISA interrupt: edge triggered and active high.
            made = IOAPICIRQ(f"{name}_irq", described.vector, 0, described.line, 0, 0)
        if isinstance(described, Interrupt):
            made.set_notification(self.cap(described.signals))
        self.allocator.spec.add_object(made)
        return made

    def object(self, described: Object):
        if described not in self.made and isinstance(described, (Interrupt, Ports)):
            self.made[described] = self._device(described)
        if described not in self.made:
            settings: dict[str, object] = {}
            if isinstance(described, CNode):
                settings["size_bits"] = described.bits
            elif described.kind == "frame":
                settings = {"size": PAGE, "paddr": described.paddr,
                            "fill": self._contents(described.data)}
            self.made[described] = self._new(described.kind, described.name, **settings)
            if isinstance(described, CNode):
                for slot, cap in described.slots.items():
                    self.made[described][slot] = self.cap(cap)
        return self.made[described]

    def cap(self, cap: Cap):
        made = self.object(cap.to)
        if cap.to.kind == "cnode":
            return self.capdl.Cap(made, guard_size=cap.guard_bits)
        if cap.to.kind in ("thread", "vspace", "interrupt", "ports"):
            return self.capdl.Cap(made)
        return self.capdl.Cap(
            made, read="R" in cap.rights, write="W" in cap.rights, grant="G" in cap.rights,
            grantreply="P" in cap.rights, badge=cap.badge or None, cached=cap.to.paddr is None)

    def _page_tables(self, vspace, vaddr: int, name: str) -> None:
        """The tables for an address without a page, as the monitor can create none."""
        level, table = self.arch.vspace(), vspace
        while level.child is not None:
            index = level.child_index(vaddr)
            level = level.child
            if index not in table:
                made = level.make_object(f"{level.type_name}_{name}_{level.base_vaddr(vaddr):x}")
                self.allocator.spec.add_object(made)
                table[index] = self.capdl.Cap(made)
            table = table[index].referent

    def domain(self, domain: Domain) -> None:
        from capdl.Allocator import AddressSpaceAllocator

        name = re.sub(r"\W", "_", domain.name)
        path = self.programs / domain.program

        class Program(self.capdl.ELF):
            def _safe_name(self) -> str:
                return name  # the library names the pages after this, and domains share programs

        program = Program(str(path), path.name, self.arch_name)
        vspace, thread = self.object(domain.vspace), self.object(domain.thread)
        space = AddressSpaceAllocator(name, vspace)
        top, count = STACK_TOP, domain.stack_pages
        if not 0 < count <= MOST_STACK_PAGES:
            raise ValueError(f"{name} cannot have {count} pages of stack")
        page, pointer, parts = first_stack_page(top, domain.arguments, [
            AT_SYSINFO, program.get_symbol_vaddr("sel4_vsyscall"),
            AT_SEL4_IPC_BUFFER_PTR, IPC_BUFFER_VADDR], program_headers(path.read_bytes()))
        ipc_buffer = Cap(Object("frame", f"{name}_ipc"), "RW")
        pages = {IPC_BUFFER_VADDR: ipc_buffer, **domain.pages}
        for i in range(count):
            data = page if i == count - 1 else b""
            pages[top - (count - i) * PAGE] = Cap(Object("frame", f"{name}_stack_{i}", data), "RW")
        last = self.object(pages[top - PAGE].to)
        last.fill = last.fill + [self._fill(at, part) for at, part in parts.items()]
        for vaddr, cap in pages.items():
            space.add_external_region_with_caps(vaddr, [PAGE], [self.cap(cap)])
        self.allocator.merge(program.get_spec(infer_tcb=False, infer_asid=False, pd=vspace,
                                              addr_space=space))
        for vaddr in domain.windows:
            self._page_tables(vspace, vaddr, name)

        thread["cspace"] = self.cap(Cap(domain.cspace, guard_bits=WORD_BITS - domain.cspace.bits
                                        - domain.extra_bits))
        thread["vspace"] = self.cap(Cap(domain.vspace))
        thread["ipc_buffer_slot"] = self.cap(ipc_buffer)
        if domain.notification is not None:
            thread["bound_notification"] = self.cap(Cap(domain.notification, "RW"))
        thread.ip, thread.sp, thread.addr = program.get_entry_point(), pointer, IPC_BUFFER_VADDR
        thread.prio, thread.max_prio = domain.priority, domain.max_priority
        thread.fault_ep_slot = domain.fault_slot

    def write(self) -> str:
        from capdl.Allocator import ASIDTableAllocator

        for domain in [*self.system.domains, self.system.monitor]:
            self.domain(domain)
        ASIDTableAllocator().allocate(self.allocator.spec)
        return repr(self.allocator.spec)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("image", choices=IMAGES)
    parser.add_argument("platform", choices=("pc99", "bcm2711"))
    commands = parser.add_subparsers(dest="command", required=True)
    for_tables = commands.add_parser("tables")
    for_spec = commands.add_parser("spec")
    for_tables.add_argument("programs", type=Path)
    for_tables.add_argument("output", type=Path)
    for_spec.add_argument("arch")
    for name in ("object_sizes", "programs", "output", "pages"):
        for_spec.add_argument(name, type=Path)
    for command in (for_tables, for_spec):
        command.add_argument("--console", action="store_true", help="for a kernel that does not print")
        command.add_argument("--limits", type=Path, help="headers for the benchmark image")
    for_spec.add_argument("--plain-cspaces", action="store_true",
                          help="for an image that only lists its capabilities (agentic/snapshot.h)")
    args = parser.parse_args()
    image = IMAGES[args.image]
    options = {"limits": args.limits} if args.limits else {}
    system = image.describe(args.platform, prints=not args.console, **options)
    if args.command == "tables":
        entries = {name: entry_point(args.programs / name) for name in image.PROGRAMS}
        args.output.write_text(tables(system, entries), encoding="utf-8")
        return

    import yaml
    from capdl.Object import register_object_sizes

    if args.plain_cspaces:
        # The kernel prints what it finds at the addresses 0, 1, 2 and so on. In the CSpace of
        # a tool server, which reaches a second CNode, these are not slot numbers.
        for domain in system.domains:
            domain.extra_bits = 0
    register_object_sizes(yaml.safe_load(args.object_sizes.read_text(encoding="utf-8")))
    writer = Writer(system, args.arch, args.programs, args.pages.name)
    args.output.write_text(writer.write(), encoding="utf-8")
    args.pages.write_bytes(writer.pages)


if __name__ == "__main__":
    main()
