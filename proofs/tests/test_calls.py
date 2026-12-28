"""The proofs in proofs/calls/ cover every function and every C file that makes kernel calls."""

from __future__ import annotations

import re
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "proofs"))

from prover.extraction import mask_source  # noqa: E402

CALLS = ROOT / "proofs" / "calls"
MONITOR = ROOT / "sandbox" / "monitor"


def theory(name: str) -> str:
    """A theory without its comments."""
    return mask_source((CALLS / name).read_text(encoding="utf-8"))[0]


def functions(header: str) -> set[str]:
    text = (MONITOR / "include" / "agentic" / header).read_text(encoding="utf-8")
    return set(re.findall(r"^\w[\w ]*\b(agentic_plat_\w+)\(", text, re.MULTILINE))


def members(name: str) -> set[str]:
    """The C functions in an inductive set of Agentic_Platform_Calls.thy."""
    source = theory("proof/Agentic_Platform_Calls.thy")
    body = source[source.index(f"inductive_set {name} ::") :]
    return set(re.findall(rf"\b(agentic_plat_\w+)'[^\"]*\\<in> {name}\b", body[: body.index("\n\n")]))


class CoverageTests(unittest.TestCase):
    def test_the_core_may_ask_for_every_function_it_has(self):
        self.assertEqual(members("asked"), functions("platform.h"))
        self.assertEqual(len(members("asked")), 10)

    def test_start_up_may_use_every_function_it_has(self):
        self.assertEqual(members("told"), functions("serve.h"))
        self.assertEqual(len(members("told")), 7)

    def test_only_files_with_a_proof_make_kernel_calls(self):
        read = set()
        for path in CALLS.glob("*.thy"):
            read |= set(re.findall(r'^install_C_file "\.\./\.\./([^"]+)"', theory(path.name), re.MULTILINE))
        make_calls = {
            path.relative_to(ROOT).as_posix()
            for path in (MONITOR / "src").rglob("*.c")
            if re.search(r"\bseL4_|sel4/|agentic/arch\.h", path.read_text(encoding="utf-8"))
        }
        self.assertEqual(read, make_calls)
        self.assertEqual(len(read), 2)

    def test_start_up_makes_only_two_kinds_of_call_itself(self):
        """The list has both of them. No proof covers start.c, so its calls are compared as text."""
        source = (ROOT / "sandbox/system/src/start.c").read_text(encoding="utf-8")
        calls = {" ".join(call.split()) for call in re.findall(r"\bseL4_\w+\([^;]*\);", source)}
        self.assertEqual(calls, {
            "seL4_CNode_Copy(seL4_CapInitThreadCNode, slot, seL4_WordBits, seL4_CapInitThreadCNode, "
            "seL4_CapNull, seL4_WordBits, seL4_NoRights);",
            "seL4_TCB_ReadRegisters(d->thread, false, 0, 1, &regs);",
        })

    def test_the_slots_of_the_monitors_own_thread_and_cnode(self):
        """own_thread and own_cnode are the numbers in the header that the proofs read."""
        header = (ROOT / "sandbox/tests/kernel/sel4/sel4.h").read_text(encoding="utf-8")
        source = theory("Agentic_Kernel_Calls.thy")
        for name, constant in (("own_thread", "seL4_CapInitThreadTCB"), ("own_cnode", "seL4_CapInitThreadCNode")):
            value = re.search(rf"\b{constant} = (\d+)", header)[1]
            self.assertIn(f'where "{name} = {value}"', source)


if __name__ == "__main__":
    unittest.main()
