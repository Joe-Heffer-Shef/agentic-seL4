#!/usr/bin/env python3
"""Write the part of seL4's own library that the monitor uses as a C file that the proofs can read.

Usage: libsel4.py [--write]

libsel4 puts the arguments of a kernel call into registers and the message buffer. Most of it
is generated when seL4 is built. This builds it for the kernel's verified configuration, at the
commit that ``sel4/tutorials-manifest.xml`` pins, and takes from it the functions in ``CALLS``
and ``SET_UP`` and everything that they need. ``translate`` has every change that it makes to the code, each
for something that the C parser of AutoCorres2 cannot read. With ``--write`` this replaces
``proofs/calls/libsel4/libsel4.c``. Otherwise it says whether that is needed.

This needs Docker and seL4's build image, so ``make test`` does not run it.
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUTPUT = ROOT / "proofs" / "calls" / "libsel4" / "libsel4.c"
MANIFEST = ROOT / "sel4" / "tutorials-manifest.xml"
CONFIG = "AARCH64_bcm2711_verified.cmake"

# The library's functions that platform_sel4.c, serve.c and start.c use to enter the kernel.
CALLS = (
    "seL4_TCB_Suspend", "seL4_TCB_Resume", "seL4_TCB_SetPriority", "seL4_TCB_ReadRegisters",
    "seL4_CNode_Copy", "seL4_CNode_Mint", "seL4_CNode_Revoke", "seL4_CNode_Delete",
    "seL4_ARM_Page_Map", "seL4_ARM_Page_Unmap", "seL4_Signal", "seL4_Yield", "seL4_Recv", "seL4_ReplyRecv",
)
# Start-up code sets the address of the message buffer with this. Without a function that sets
# it, the C parser takes the variable for a constant, which is zero.
SET_UP = ("seL4_SetIPCBuffer",)
# The registers through which seL4 takes a call and answers it, by the numbers of the hardware.
REGISTERS = (7, 0, 1, 2, 3, 4, 5)

HEADER = f"""\
/*
 * The functions of seL4's library (libsel4) that the monitor uses to enter the kernel.
 *
 * proofs/libsel4.py wrote this file. Do not edit it.
 * It is libsel4 at commit @COMMIT@,
 * for {CONFIG}, after the C preprocessor.
 *
 * Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
 * SPDX-License-Identifier: BSD-2-Clause
 *
 * Changes:
 *   - Attributes and __thread are left out. __sel4_ipc_buffer is called sel4_ipc_buffer.
 *   - An enum that seL4 pads to the size of a long has the type unsigned long.
 *   - "asm volatile("svc #0" ...)" is a call to enter_kernel, with what the code put into
 *     the registers x7 and x0 to x5. The variables that the assembly gives a value get it from
 *     returned_register. any_register stands for a register that the code does not set.
 */

/* Proofs only: the instruction that enters the kernel, and the registers around it. */
void enter_kernel(@REGISTERS@);
unsigned long any_register(void);
unsigned long returned_register(void);
"""

BUILD = """set -eu
S=/seL4 L=/seL4/libsel4
mkdir /tmp/build && cd /tmp/build
{ cmake -G Ninja -C $S/configs/@CONFIG@ -DCMAKE_TOOLCHAIN_FILE=$S/gcc.cmake \\
    -DCROSS_COMPILER_PREFIX=aarch64-linux-gnu- $S && ninja sel4_generated; } >log 2>&1 || { tail -n 40 log >&2; exit 1; }
echo '#include <sel4/sel4.h>' >all.c
aarch64-linux-gnu-gcc -E -P -DNDEBUG -I$L/include -I$L/arch_include/arm -I$L/sel4_arch_include/aarch64 \\
    -I$L/sel4_plat_include/bcm2711 -I$L/mode_include/64 -Igen_config -Iautoconf -Ilibsel4/gen_config \\
    -Ilibsel4/autoconf -Ilibsel4/include -Ilibsel4/arch_include/arm -Ilibsel4/sel4_arch_include/aarch64 all.c
"""


class TranslateError(Exception):
    pass


def pinned_commit() -> str:
    return re.search(r'<project name="seL4\.git" .*?revision="([0-9a-f]+)"', MANIFEST.read_text(encoding="utf-8"))[1]


def library_source(commit: str) -> str:
    """The headers of libsel4 as one text, from the C preprocessor."""
    sources = Path(os.environ.get("PROOF_SOURCES_DIR", ROOT / "workspace" / "proof-sources"))
    kernel = sources / f"sel4-git-{commit}"
    if not kernel.is_dir():
        subprocess.run([ROOT / "scripts" / "fetch-proof-sources.sh", "sel4"], check=True, stdout=sys.stderr)
    image = os.environ.get("SEL4_IMAGE", "trustworthysystems/camkes:latest")
    return subprocess.run(
        ["docker", "run", "--rm", "--entrypoint", "bash", "-e", "HOME=/tmp", "-v", f"{kernel}:/seL4:ro",
         image, "-c", BUILD.replace("@CONFIG@", CONFIG)],
        check=True, stdout=subprocess.PIPE, text=True,
    ).stdout


def _closing(text: str, start: int) -> int:
    """The position after the bracket that closes the one at ``start``."""
    depth = 0
    for position in range(start, len(text)):
        if text[position] in "({[":
            depth += 1
        elif text[position] in ")}]":
            depth -= 1
            if depth == 0:
                return position + 1
    raise TranslateError("a bracket is not closed")


def plain_names(text: str) -> str:
    """Without attributes, and with no name that C keeps for the compiler."""
    while match := re.search(r"\s*__attribute__\s*(?=\()", text):
        text = text[: match.start()] + text[_closing(text, match.end()):]
    return re.sub(r"\b__thread\s+", "", text).replace("__sel4_ipc_buffer", "sel4_ipc_buffer")


def top_level(text: str) -> list[str]:
    """The declarations and functions of a C file, in order."""
    items, start, position = [], 0, 0
    while position < len(text):
        if text[position] in "({[":
            opened, position = position, _closing(text, position)
            ends = text[opened] == "{" and text[start:opened].rstrip().endswith(")")
        else:
            ends = text[position] == ";"
            position += 1
        if ends:
            items.append(text[start:position].strip())
            start = position
    return items


def defined(item: str) -> set[str]:
    """The names that a declaration or function defines."""
    if item.endswith("}"):  # a function
        return {re.search(r"(\w+)\s*\(", item)[1]}
    names = set(re.findall(r"(\w+)(?:\s*\[[^\]]*\])*\s*;$", item))
    if tag := re.search(r"\b(?:struct|enum|union)\s+(\w+)\s*\{", item):
        names.add(tag[1])
    if enum := re.search(r"\benum\b[^{]*\{(.*)\}", item, re.DOTALL):
        names |= set(re.findall(r"(?:^|,)\s*(\w+)", enum[1]))
    return names


def needed(items: list[str], wanted: tuple[str, ...]) -> list[str]:
    """The items that define what is wanted, and those that they use, in their order."""
    where: dict[str, int] = {}
    for number, item in enumerate(items):
        # A prototype never stands in for the function itself.
        if not re.search(r"\)\s*;$", item):
            for name in defined(item):
                where.setdefault(name, number)
    if missing := [name for name in wanted if name not in where]:
        raise TranslateError(f"libsel4 does not define {', '.join(missing)}")
    chosen, todo = set(), [where[name] for name in wanted]
    while todo:
        if (number := todo.pop()) not in chosen:
            chosen.add(number)
            todo += [where[name] for name in set(re.findall(r"\b[A-Za-z_]\w*", items[number])) if name in where]
    return [items[number] for number in sorted(chosen)]


_ASM_RE = re.compile(r'asm volatile\(\s*"svc #0"\s*:(.*?)\);', re.DOTALL)
_REGISTER_RE = re.compile(r'register seL4_Word (\w+) asm\("x(\d)"\)( = [^;]+)?;')


def translate_entry(item: str) -> str:
    """Write a function that enters the kernel without assembly."""
    in_register = {}
    for name, number, _ in _REGISTER_RE.findall(item):
        if int(number) not in REGISTERS or int(number) in in_register:
            raise TranslateError(f"a second variable for x{number}, or an unknown register: {item}")
        in_register[int(number)] = name
    if not in_register:
        return item
    found = _ASM_RE.findall(item)
    if len(found) != 1:
        raise TranslateError(f"not one entry to the kernel: {item}")
    parts = [part.strip() for part in found[0].split(":")]
    outputs = re.findall(r'"([+=]r)"\((\w+)\)', parts[0])
    inputs = re.findall(r'"(r)"\((\w+)\)', parts[1])
    used = [name for _, name in outputs + inputs]
    rest = re.sub(r'"[+=]?r"\(\w+\)|[\s,]', "", parts[0] + parts[1])
    if rest or sorted(used) != sorted(in_register.values()) or parts[2:] not in ([], ['"memory"']):
        raise TranslateError(f"unknown operands: {item}")
    # Only an operand that the assembly reads is sure to be in its register at the entry.
    read = {name for kind, name in outputs + inputs if kind != "=r"}
    holds = {number: name for number, name in in_register.items() if name in read}
    unset = [number for number in REGISTERS if number not in holds]
    entry = "".join(f"seL4_Word unset{number} = any_register();\n    " for number in unset)
    entry += f"enter_kernel({', '.join(holds.get(number, f'unset{number}') for number in REGISTERS)});"
    entry += "".join(f"\n    {name} = returned_register();" for _, name in outputs)
    item = _ASM_RE.sub(lambda _: entry, item)
    return _REGISTER_RE.sub(lambda m: f"seL4_Word {m[1]}{m[3] or ''};", item)


def translate(item: str) -> str:
    padding = re.compile(r",?\s*_enum_pad_\w+ = \(\(1ULL << \(\(sizeof\(long\)\*8\) - 1\)\) - 1\),?")
    if padding.search(item):
        body, name = re.fullmatch(r"typedef enum \w*\s*(\{.*\})\s*(\w+);", padding.sub("", item), re.DOTALL).groups()
        item = f"enum {body};\ntypedef unsigned long {name};"
    # Tells the compiler not to move accesses to memory across it. The C that the proofs read has a fixed order.
    item = re.sub(r'\n\s*asm volatile\("" ::: "memory"\);', "", item)
    item = translate_entry(item)
    if "asm" in item:
        raise TranslateError(f"unknown assembly: {item}")
    return re.sub(r"[ \t]+$", "", item, flags=re.MULTILINE)


def render(source: str, commit: str) -> str:
    items = needed(top_level(plain_names(source)), CALLS + SET_UP)
    registers = ", ".join(f"unsigned long x{number}" for number in REGISTERS)
    header = HEADER.replace("@COMMIT@", commit).replace("@REGISTERS@", registers)
    return header + "\n" + "\n\n".join(translate(item) for item in items) + "\n"


def main(argv: list[str]) -> int:
    if argv not in ([], ["--write"]):
        print(__doc__, file=sys.stderr)
        return 2
    commit = pinned_commit()
    text = render(library_source(commit), commit)
    if argv:
        OUTPUT.parent.mkdir(exist_ok=True)
        OUTPUT.write_text(text, encoding="utf-8")
    elif not OUTPUT.is_file() or OUTPUT.read_text(encoding="utf-8") != text:
        print(f"{OUTPUT.relative_to(ROOT)} is out of date: run python3 proofs/libsel4.py --write", file=sys.stderr)
        return 1
    print(f"{OUTPUT.relative_to(ROOT)} matches libsel4 at {commit}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
