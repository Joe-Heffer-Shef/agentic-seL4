"""Tests of the audit of proofs/afp/: python3 -m unittest discover -s proofs/tests."""

from __future__ import annotations

import shutil
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "proofs"))

import audit  # noqa: E402

THEORY = "Agentic_BD_Security.thy"


class AfpImportTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.directory = self.root / "proofs" / "afp"
        shutil.copytree(ROOT / "proofs" / "afp", self.directory)

    def problems(self) -> list[str]:
        result = audit.audit(root=self.root)
        return result.errors + [str(f) for f in result.axioms]

    def test_the_session_is_accepted(self):
        self.assertEqual(self.problems(), [])

    def test_changes_are_rejected(self):
        for name, old, new, message in (
            ("ROOT", "timeout = 300", "timeout = 300, quick_and_dirty", "differs from the session"),
            ("ROOT", "    Bounded_Deducibility_Security\n", "    Bounded_Deducibility_Security AutoCorres2\n", "differs"),
            ("ROOT", "= Agentic_seL4 +", "= AutoCorres2 +", "differs"),
            (THEORY, "Abstract_BD_Security\nbegin", "BD_Security\nbegin", "may import only"),
            (THEORY, "Abstract_BD_Security\nbegin", 'Abstract_BD_Security "HOL-Library.Multiset"\nbegin', "may import only"),
            (THEORY, "theorem any_run_bd_secure:", "ML \\<open>val x = 1\\<close>\ntheorem any_run_bd_secure:", "'ML'"),
            (THEORY, 'show "valid_trace x_config {} (s v, es)" by (simp add: valid_trace_def s_def sys_ok_boot callers_boot)', 'show "valid_trace x_config {} (s v, es)" sorry', "'sorry' is not allowed"),
            (THEORY, "theorem any_run_bd_secure:", "axiomatization where x: False\ntheorem any_run_bd_secure:", "axiomatization"),
            ("reviewed.sha256", "Abstract_BD_Security.thy", "BD_Security.thy", "must hold the digest"),
        ):
            with self.subTest(new=new):
                path = self.directory / name
                text = path.read_text(encoding="utf-8")
                self.assertEqual(text.count(old), 1)
                path.write_text(text.replace(old, new), encoding="utf-8")
                self.assertTrue(any(message in p for p in self.problems()), self.problems())
                path.write_text(text, encoding="utf-8")

    def test_other_files_are_rejected(self):
        (self.directory / "Extra.thy").write_text("theory Extra imports Main begin end\n", encoding="utf-8")
        self.assertTrue(any("not allowed here" in p for p in self.problems()))


if __name__ == "__main__":
    unittest.main()
