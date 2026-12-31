"""The proofs in proofs/calls/ cover every function and every C file that they say they cover."""

from __future__ import annotations

import re
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "proofs"))

import libsel4  # noqa: E402
from prover.extraction import mask_source  # noqa: E402

CALLS = ROOT / "proofs" / "calls"
MONITOR = ROOT / "sandbox" / "monitor"
START = ROOT / "sandbox" / "system" / "src" / "start.c"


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
            for path in [*(MONITOR / "src").rglob("*.c"), START]
            if re.search(r"\bseL4_|sel4/|agentic/arch\.h", path.read_text(encoding="utf-8"))
        }
        self.assertEqual(read, make_calls)
        self.assertEqual(len(read), 3)

    def test_what_start_up_uses_from_other_files_is_covered(self):
        """Agentic_Start_C.thy says what each function does that start.c calls in another file."""
        source = without_comments(START.read_text(encoding="utf-8"))
        own = set(re.findall(r"^(?:static )?\w[\w ]*?\b(\w+)\([^;]*?\)\n\{", source, re.MULTILINE))
        called = set(re.findall(r"\b((?:agentic|seL4)_\w+)\(", source)) - own
        snapshot = {"agentic_snapshot_domains", "agentic_snapshot_self"}  # empty, and in the header
        described = set(re.findall(r"^overloading (\w+)_body\b", theory("Agentic_Start_C.thy"), re.MULTILINE))
        self.assertEqual(called - snapshot, described)
        # Those of the monitor have proofs. The other one makes no kernel call.
        elsewhere = called - snapshot - functions("platform.h") - functions("serve.h")
        self.assertEqual(
            elsewhere,
            {"agentic_console_open", "agentic_set_up", "agentic_serve", "seL4_CNode_Copy", "seL4_TCB_ReadRegisters"},
        )
        console = without_comments((ROOT / "sandbox/system/src/console.c").read_text(encoding="utf-8"))
        self.assertIsNone(re.search(r"\bseL4_\w+\(", console))

    def test_the_slots_of_the_monitors_own_thread_and_cnode(self):
        """own_thread and own_cnode are the numbers in the header that the proofs read."""
        header = (ROOT / "sandbox/tests/kernel/sel4/sel4.h").read_text(encoding="utf-8")
        source = theory("Agentic_Kernel_Calls.thy")
        for name, constant in (("own_thread", "seL4_CapInitThreadTCB"), ("own_cnode", "seL4_CapInitThreadCNode")):
            value = re.search(rf"\b{constant} = (\d+)", header)[1]
            self.assertIn(f'where "{name} = {value}"', source)


def without_comments(source: str) -> str:
    return re.sub(r"/\*.*?\*/", "", source, flags=re.DOTALL)


def prototypes(source: str) -> dict[str, list[str]]:
    """The types of each seL4 function's result and arguments, with the names of number types resolved."""
    source = without_comments(source)
    typedefs = re.findall(r"^typedef (\w[\w ]*?) (\w+);", source, re.MULTILINE)
    meaning = {name: kind for kind, name in typedefs}

    def resolve(declared: str) -> str:
        words = declared.replace("*", " * ").split()
        kind = " ".join(word for word in words if word not in ("static", "inline", "*"))
        if kind in ("seL4_CapRights_t", "seL4_MessageInfo_t"):  # one word in both
            return kind
        while kind in meaning:
            kind = meaning[kind]
        kind = {"unsigned long int": "uint64_t", "unsigned long": "uint64_t", "unsigned char": "uint8_t"}.get(kind, kind)
        return kind + "*" * words.count("*")

    found = {}
    for result, name, arguments in re.findall(r"^([\w ]+?)\s+(seL4_\w+)\(([^()]*)\)\s*[;{]", source, re.MULTILINE):
        listed = [] if arguments.strip() == "void" else arguments.split(",")
        found[name] = [resolve(result), *(resolve(re.sub(r"\w+\s*$", "", argument)) for argument in listed)]
    return found


class ToolTests(unittest.TestCase):
    """The proofs about the tool servers are about the code that runs."""

    # Each file that a proof reads, the servers' code that it includes, and the theories with the proof.
    READ = {
        "any_tool.c": (
            ("tools/common/dispatch.c", "tools/common/main.c"),
            "Agentic_Dispatch_C",
            ("Agentic_Clean_Up", "Agentic_Requests", "Agentic_Server_Turns"),
        ),
        "sanitiser.c": (("tools/sanitiser/tool.c",), "Agentic_Sanitiser_C", ("Agentic_Sanitiser",)),
        "credential_store.c": (("tools/credential-store/tool.c",), "Agentic_Credentials_C", ("Agentic_Credentials",)),
        "networked_tool.c": (("network/src/remote.c",), "Agentic_Remote_C", ("Agentic_Remote",)),
        "code_exec.c": (("tools/code-exec/tool.c",), "Agentic_Code_Exec_C", ("Agentic_Held_Code",)),
        "file_store.c": (("tools/file-store/tool.c",), "Agentic_File_Store_C", ("Agentic_File_Store",)),
    }
    # The files that declare what the parser needs to know of code that is not there. The others only include.
    DECLARES = {"any_tool.c", "networked_tool.c"}

    def test_each_proof_reads_the_servers_own_code(self):
        self.assertEqual({path.name for path in CALLS.glob("*.c")}, set(self.READ))
        for name, (code, reader, _) in self.READ.items():
            source = without_comments((CALLS / name).read_text(encoding="utf-8"))
            included = re.findall(r'#include "../../sandbox/([^"]+\.c)"', source)
            self.assertEqual(included, list(code))
            self.assertIn(f'install_C_file "{name}"', theory(f"{reader}.thy"))
            if name not in self.DECLARES:
                self.assertEqual(len(source.split()), 2, "nothing else is in the file")

    def stated(self, name: str) -> set[str]:
        """The functions of badges that the theorems about a file are about."""
        theorems = " ".join(
            statement
            for proof in self.READ[name][2]
            for statement in re.findall(
                r"^theorem .*?^(?:proof|  unfolding|  by)\b", theory(f"proof/{proof}.thy"), re.MULTILINE | re.DOTALL
            )
        )
        return set(re.findall(r"\b(\w+)' badge\b", theorems))

    def test_every_function_of_a_server_with_a_proof_has_one(self):
        """The functions in a server's table are the ones that the monitor and its clients reach."""
        for name in ("sanitiser.c", "credential_store.c"):
            reached = self.reached(self.READ[name][0][0])
            self.assertIn("handle", reached)
            self.assertEqual(set(reached.values()) - self.stated(name), set(), name)

    @staticmethod
    def reached(path: str) -> dict[str, str]:
        source = (ROOT / "sandbox" / path).read_text(encoding="utf-8")
        table = source[source.index("agentic_this_tool = {") :]
        return dict(re.findall(r"\.(?!name)(\w+) = (\w+)", table))

    def test_every_clean_up_has_a_proof(self):
        """But for the tools that keep a TLS connection, whose clean-up also closes it."""
        proved = set().union(*(self.stated(name) for name in self.READ))
        without = {}
        for path in sorted((ROOT / "sandbox/tools").rglob("*.c")):
            if "agentic_this_tool = {" in path.read_text(encoding="utf-8"):
                table = self.reached(str(path.relative_to(ROOT / "sandbox")))
                missing = {table["drain"], table["abort"]} - proved
                if missing:
                    without[path.name] = missing
        self.assertEqual(without, dict.fromkeys(("fetch.c", "provider.c", "smtp.c"), {"outside_abort"}))
        outside = (ROOT / "sandbox/tools/tls/outside.c").read_text(encoding="utf-8")
        body = re.search(r"^bool outside_abort\(.*?^\}", outside, re.MULTILINE | re.DOTALL)[0]
        self.assertIn("bool ok = agentic_remote_abort(badge);", body)
        self.assertIn("return ok;", body)

    def test_the_interpreter_is_all_that_the_proof_leaves_out(self):
        code_exec = (ROOT / "sandbox/tools/code-exec/tool.c").read_text(encoding="utf-8")
        self.assertEqual(re.findall(r'#include "([^"]+)"', code_exec), ["interpreter.h"])
        interpreter = without_comments((ROOT / "sandbox/tools/code-exec/interpreter.c").read_text(encoding="utf-8"))
        self.assertNotIn("held_pool", interpreter)
        self.assertEqual(set(re.findall(r"\bagentic_tool_\w+(?=\()", interpreter)), {"agentic_tool_put"})

    def test_the_words_for_the_c_parser_change_nothing_when_compiled(self):
        header = (ROOT / "sandbox/tools/include/agentic/tool.h").read_text(encoding="utf-8")
        self.assertIn("#define AGENTIC_TOOL_NAME(text) text\n", header)
        self.assertIn("#define AGENTIC_TOOL_CALLS(function)\n", header)


class LibraryTests(unittest.TestCase):
    """proofs/calls/libsel4/libsel4.c is seL4's code for the calls that the monitor makes."""

    LIBRARY = CALLS / "libsel4" / "libsel4.c"

    def test_it_is_at_the_pinned_commit(self):
        self.assertIn(f"libsel4 at commit {libsel4.pinned_commit()},", self.LIBRARY.read_text(encoding="utf-8"))

    def test_it_has_every_function_that_enters_the_kernel(self):
        header = (ROOT / "sandbox/tests/kernel/sel4/sel4.h").read_text(encoding="utf-8")
        declared = set(re.findall(r"^\w+ (seL4_\w+)\([^{]*?\);", header, re.MULTILINE))
        at_the_kernel = declared - {"seL4_GetMR", "seL4_SetMR"}
        self.assertEqual({name for name in at_the_kernel if "_X86_" not in name}, set(libsel4.CALLS))

    def test_a_theorem_about_each_function_is_checked(self):
        source, checks = theory("proof/Agentic_Library_Calls.thy"), theory("proof/Agentic_Call_Checks.thy")
        proved = dict(re.findall(r"^theorem (\w+_passes):.*?\"(seL4_\w+)'", source, re.MULTILINE | re.DOTALL))
        self.assertEqual(sorted(proved.values()), sorted(libsel4.CALLS))
        for name in proved:
            self.assertIn(f"libsel4_global_addresses.{name}\n", checks)

    def test_the_proofs_about_the_monitor_use_the_same_functions(self):
        """The header that those proofs read declares each function as seL4 does."""
        header = prototypes((ROOT / "sandbox/tests/kernel/sel4/sel4.h").read_text(encoding="utf-8"))
        library = prototypes(self.LIBRARY.read_text(encoding="utf-8"))
        for name in libsel4.CALLS:
            # The header has int for a truth value.
            self.assertEqual(header[name], [kind.replace("signed char", "int") for kind in library[name]], name)

    def test_only_the_marked_places_enter_the_kernel(self):
        source = without_comments(self.LIBRARY.read_text(encoding="utf-8"))
        self.assertNotIn("asm", source)
        self.assertEqual(len(re.findall(r"^\s+enter_kernel\(", source, re.MULTILINE)), 4)


class TranslationTests(unittest.TestCase):
    ENTRY = """static void f(seL4_Word sys, seL4_Word a)
{
    register seL4_Word destptr asm("x0") = a;
    register seL4_Word info asm("x1");
    register seL4_Word scno asm("x7") = sys;
    asm volatile(
        "svc #0"
        : "+r"(destptr), "=r"(info)
        : "r"(scno)
        : "memory"
    );
}"""

    def test_each_variable_goes_to_the_register_it_names(self):
        text = libsel4.translate(self.ENTRY)
        self.assertIn("enter_kernel(scno, destptr, unset1, unset2, unset3, unset4, unset5);", text)
        self.assertIn("seL4_Word unset1 = any_register();", text)
        self.assertIn("info = returned_register();", text)
        self.assertNotIn("asm", text)

    def test_unknown_assembly_is_refused(self):
        for old, new in (
            ('"x1"', '"x0"'),  # two variables in one register
            ('"x1"', '"x6"'),
            ('"r"(scno)', '"m"(scno)'),
            ('"r"(scno)', ""),  # a register variable that the assembly does not mention
            ("svc #0", "svc #1"),
        ):
            with self.subTest(new=new), self.assertRaises(libsel4.TranslateError):
                libsel4.translate(self.ENTRY.replace(old, new))

    def test_only_what_is_needed_is_kept(self):
        items = libsel4.top_level("typedef int a; typedef int b; int g(void); int g(void) { return h(); } a h(void) { }")
        kept = libsel4.needed(items, ("g",))
        self.assertEqual(kept, ["typedef int a;", "int g(void) { return h(); }", "a h(void) { }"])
        with self.assertRaises(libsel4.TranslateError):
            libsel4.needed(items, ("missing",))


if __name__ == "__main__":
    unittest.main()
