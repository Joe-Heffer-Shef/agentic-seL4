"""Tests of the audit of proofs/afp/, proofs/integrity/, proofs/joined/ and proofs/calls/: python3 -m unittest discover -s proofs/tests."""

from __future__ import annotations

import shutil
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "proofs"))

import audit  # noqa: E402


class SessionTests:
    """The tests that each session gets. ``changes`` lists file, old text, new text and message."""

    name: str
    changes: tuple[tuple[str, str, str, str], ...]

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.directory = self.root / "proofs" / self.name
        shutil.copytree(ROOT / "proofs" / self.name, self.directory)

    def problems(self) -> list[str]:
        result = audit.audit(root=self.root)
        return result.errors + [str(f) for f in result.axioms]

    def test_the_session_is_accepted(self):
        self.assertEqual(self.problems(), [])

    def test_changes_are_rejected(self):
        for name, old, new, message in self.changes:
            with self.subTest(new=new):
                path = self.directory / name
                text = path.read_text(encoding="utf-8")
                self.assertEqual(text.count(old), 1)
                path.write_text(text.replace(old, new), encoding="utf-8")
                self.assertTrue(
                    any(message in p for p in self.problems()), self.problems()
                )
                path.write_text(text, encoding="utf-8")

    def test_other_files_are_rejected(self):
        (self.directory / "Extra.thy").write_text(
            "theory Extra imports Main begin end\n", encoding="utf-8"
        )
        self.assertTrue(any("not allowed here" in p for p in self.problems()))


class AfpTests(SessionTests, unittest.TestCase):
    name = "afp"
    changes = (
        (
            "ROOT",
            "timeout = 300",
            "timeout = 300, quick_and_dirty",
            "differs from the session",
        ),
        (
            "ROOT",
            "    Bounded_Deducibility_Security\n",
            "    Bounded_Deducibility_Security AutoCorres2\n",
            "differs",
        ),
        ("ROOT", "= Agentic_seL4 +", "= AutoCorres2 +", "differs"),
        (
            "Agentic_BD_Security.thy",
            "Abstract_BD_Security\nbegin",
            "BD_Security\nbegin",
            "may import only",
        ),
        (
            "Agentic_BD_Security.thy",
            "Abstract_BD_Security\nbegin",
            'Abstract_BD_Security "HOL-Library.Multiset"\nbegin',
            "may import only",
        ),
        (
            "Agentic_BD_Security.thy",
            "theorem any_run_bd_secure:",
            "ML \\<open>val x = 1\\<close>\ntheorem any_run_bd_secure:",
            "'ML'",
        ),
        (
            "Agentic_BD_Security.thy",
            'show "valid_trace x_config {} (s v, es)" by (simp add: valid_trace_def s_def sys_ok_boot callers_boot)',
            'show "valid_trace x_config {} (s v, es)" sorry',
            "'sorry' is not allowed",
        ),
        (
            "Agentic_BD_Security.thy",
            "theorem any_run_bd_secure:",
            "axiomatization where x: False\ntheorem any_run_bd_secure:",
            "axiomatization",
        ),
        (
            "reviewed.sha256",
            "Abstract_BD_Security.thy",
            "BD_Security.thy",
            "must hold the digest",
        ),
    )


class IntegrityTests(SessionTests, unittest.TestCase):
    name = "integrity"
    changes = (
        (
            "ROOT",
            "timeout = 1800",
            "timeout = 1800, skip_proofs",
            "differs from the session",
        ),
        ("ROOT", "= Access +", "= InfoFlow +", "differs"),
        (
            "Agentic_Integrity.thy",
            '"Access.ArchADT_AC"',
            '"InfoFlow.InfoFlow"',
            "may import only",
        ),
        (
            "Agentic_Integrity.thy",
            "theorem kernel_entry_integrity:",
            "axiomatization where x: False\ntheorem kernel_entry_integrity:",
            "axiomatization",
        ),
        (
            "Agentic_Integrity.thy",
            "  then show ?thesis using in_held_by_parties[of x Types.Write y aag s] by simp",
            "  show ?thesis sorry",
            "'sorry' is not allowed",
        ),
        ("ROOT", '"../calls"', '"../refinement"', "differs"),
        (
            "Agentic_Monitor_Calls.thy",
            '"../calls/Agentic_Kernel_Calls"',
            '"../calls/Agentic_Platform_C"',
            "may import only",
        ),
        (
            "Agentic_Monitor_Calls.thy",
            "    with answer 3 show ?thesis by simp",
            "    show ?thesis sorry",
            "'sorry' is not allowed",
        ),
        (
            "Agentic_Monitor_Plan.thy",
            "imports Agentic_Monitor_Calls",
            "imports Agentic_Monitor_Calls Main",
            "may import only",
        ),
        (
            "Agentic_Suspend.thy",
            "imports Agentic_Monitor_At_Work",
            "imports Agentic_Monitor_At_Work InfoFlow.InfoFlow",
            "may import only",
        ),
        (
            "Agentic_Grants.thy",
            "imports Agentic_Suspend",
            "imports Agentic_Suspend InfoFlow.InfoFlow",
            "may import only",
        ),
        (
            "Agentic_Memory.thy",
            "imports Agentic_Page_Calls",
            "imports Agentic_Page_Calls InfoFlow.InfoFlow",
            "may import only",
        ),
        (
            "Agentic_Start_Up.thy",
            '"../calls/Agentic_Agent_Layout"',
            '"../calls/Agentic_Platform_C"',
            "may import only",
        ),
    )


class JoinedTests(SessionTests, unittest.TestCase):
    name = "joined"
    changes = (
        ("ROOT", "timeout = 7200", "timeout = 7200, skip_proofs", "differs from the session"),
        ("ROOT", "= Agentic_seL4_Integrity +", "= Refine +", "differs"),
        ("Agentic_Both_Sides.thy", "Agentic_seL4_Refinement.Agentic_C_Covers", "Agentic_seL4_Refinement.Agentic_C_Kernel", "may import only"),
        (
            "proof/Agentic_Joined.thy",
            "  by (rule kernel_confidentiality[OF c_sel4_follows assms])",
            "  sorry",
            "'sorry' is not allowed",
        ),
        (
            "proof/Agentic_Joined.thy",
            "theorem sel4_confidentiality:",
            "axiomatization where x: False\ntheorem sel4_confidentiality:",
            "axiomatization",
        ),
    )


class CallsTests(SessionTests, unittest.TestCase):
    name = "calls"
    changes = (
        ("ROOT", "session Agentic_seL4_Kernel_Calls in proof", "session Agentic_seL4_Kernel_Calls in other", "differs"),
        ("ROOT", "= AutoCorres2_Main +", '= AutoCorres2_Main +\n  sessions "HOL-ex"', "differs"),
        ("ROOT", "    Agentic_Call_Checks", "    Agentic_Call_Checks (condition = X)", "differs"),
        # This library theory has a proof method that runs ML.
        (
            "Agentic_Layout.thy",
            "imports Agentic_Kernel_Calls",
            'imports Agentic_Kernel_Calls "HOL-ex.Cartouche_Examples"',
            "may import only",
        ),
        (
            "Agentic_Layout.thy",
            "imports Agentic_Kernel_Calls",
            'imports Agentic_Kernel_Calls keywords ",(*"',
            "may import only",
        ),
        (
            "proof/Agentic_Call_Checks.thy",
            "@{thms agent_layout_fits agent_layout_apart platform_results serve_results start_results library_results\n"
            "      shared_tool_results server_loop_results sanitiser_results credentials_results other_tool_results}",
            "@{thms TrueI}",
            "does not check platform_makes_listed_calls for oracles",
        ),
        (
            "proof/Agentic_Call_Checks.thy",
            "  serve_global_addresses.serve_makes_listed_calls\n",
            "",
            "does not check serve_makes_listed_calls for oracles",
        ),
        (
            "Agentic_Platform_C.thy",
            "new_C_include_dir \"c-include\"",
            "declare [[c_parser_assume_fnspec]]\nnew_C_include_dir \"c-include\"",
            "c_parser_assume_fnspec",
        ),
        ("libsel4/libsel4.c", "/* ", "/** ", "takes '/**' for an instruction"),
    )


if __name__ == "__main__":
    unittest.main()
