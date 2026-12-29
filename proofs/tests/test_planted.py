"""Unit tests for the planted-error runner. Run with: make test"""

from __future__ import annotations

import contextlib
import io
import os
import re
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import planted  # noqa: E402

sys.path.insert(0, str(planted.ROOT / "scripts"))

import ci_plan  # noqa: E402

THEORY = '''theory T imports Main begin
definition d :: nat where "d \\<equiv> 1"
lemma d_one: "d = 1"
  by (simp add: d_def)
lemma other: "True"
  by simp
end
'''
ROOT_FILE = "session Agentic_seL4 = HOL +\n  options [timeout = 300]\n  theories\n    T\n"
DATA = {
    "theory": [
        {"id": "two", "description": "d is 2", "file": "T.thy", "find": "equiv> 1", "replace": "equiv> 2",
         "caught_by": "d_one"}
    ]
}  # fmt: skip


def _error(line: int) -> str:
    return (
        "Planted_two FAILED (see also ...)\n"
        f'*** Failed to finish proof (line {line} of "/planted/two/T.thy"):\n'
        f'*** At command "by" (line {line} of "/planted/two/T.thy")\n'
    )


class PlantedTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        source = Path(tmp.name) / "source"
        source.mkdir()
        (source / "T.thy").write_text(THEORY, encoding="utf-8")
        (source / "ROOT").write_text(ROOT_FILE, encoding="utf-8")
        self.dir = Path(tmp.name) / "out"
        planted.prepare(self.dir, DATA, source)

    def judge(self, log: str) -> list[str]:
        with contextlib.redirect_stdout(io.StringIO()):
            return planted.judge(self.dir, log, DATA)

    def test_register_matches_the_sources(self):
        data = planted.load()
        with tempfile.TemporaryDirectory() as tmp:
            planted.prepare(Path(tmp) / "out", data)
            planted.prepare_c(Path(tmp) / "c", data)
            planted.prepare_calls(Path(tmp) / "calls", data)

    def test_prepare_changes_only_the_planted_copy(self):
        self.assertEqual((self.dir / "baseline" / "T.thy").read_text(encoding="utf-8"), THEORY)
        self.assertIn("equiv> 2", (self.dir / "two" / "T.thy").read_text(encoding="utf-8"))
        self.assertIn("session Planted_two", (self.dir / "two" / "ROOT").read_text(encoding="utf-8"))

    def test_a_copy_builds_only_up_to_the_theory_that_catches_the_error(self):
        with tempfile.TemporaryDirectory() as tmp:
            planted.prepare(Path(tmp) / "out", planted.load())
            listed = {
                name: (Path(tmp) / "out" / name / "ROOT").read_text(encoding="utf-8").split("  theories\n")[1].split()
                for name in (
                    "baseline",
                    "taint_without_cutoff",
                    "revoke_leaves_copies",
                    "extra_assumption",
                    "unquoted_hypothesis",
                    "ml_in_print_translation",
                )
            }
        self.assertGreater(len(listed["baseline"]), 1)
        self.assertEqual(listed["taint_without_cutoff"], ["Agentic_Dynamic_Flow"])
        self.assertEqual(listed["revoke_leaves_copies"], ["Agentic_Actions"])
        self.assertEqual(listed["extra_assumption"], ["Agentic_Checks"])
        self.assertEqual(listed["unquoted_hypothesis"], ["Agentic_Checks"])
        self.assertEqual(listed["ml_in_print_translation"], ["Agentic_Checks"])

    def test_unchanged_theories_are_shared_and_changed_ones_are_checked_again(self):
        needs = {p.stem: planted._theory_imports(p.stem, planted.THEORIES) for p in planted.THEORIES.glob("*.thy")}
        data = planted.load()
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "out"
            planted.prepare(out, data)
            parent, own = {}, {}
            for name in (out / "ROOTS").read_text(encoding="utf-8").split():
                root = (out / name / "ROOT").read_text(encoding="utf-8")
                parent[name] = re.search(rf"session Planted_{name} = (?:Planted_)?(\w+) \+", root)[1]
                own[name] = {p.stem: p.read_text(encoding="utf-8") for p in (out / name).glob("*.thy")}
            listed = {n: (out / n / "ROOT").read_text(encoding="utf-8").split("  theories\n")[1].split() for n in own}

        def ancestors(name: str) -> dict[str, str]:
            """The session that checks each theory that a session takes from its ancestors."""
            found = {}
            while (name := parent[name]) != "HOL":
                self.assertTrue(name.startswith(planted.BASE_PREFIX))
                self.assertFalse(found.keys() & own[name].keys())
                found |= dict.fromkeys(own[name], f"Planted_{name}")
            return found

        self.assertEqual(own["baseline"].keys() | ancestors("baseline").keys(), needs.keys())
        changed = {e["id"]: {Path(f).stem for f in planted.edits_by_file(e)} for k in ("theory", "audit") for e in data[k]}
        for name, theories in own.items():
            shared = ancestors(name)
            edited = changed.get(name, set())
            with self.subTest(session=name):
                self.assertFalse(theories.keys() & shared.keys())
                needed = set().union(*(needs[t] for t in listed[name]))
                self.assertLessEqual(needed, theories.keys() | shared.keys())
                self.assertEqual(edited, edited & theories.keys())
                self.assertFalse([t for t in shared if needs[t] & edited])
                for theory, source in theories.items():
                    original = (planted.THEORIES / f"{theory}.thy").read_text(encoding="utf-8")
                    before, after = (planted._IMPORTS_RE.search(planted.mask_source(x)[0])[1] for x in (original, source))
                    want = [f"{shared[i]}.{i}" if i in shared else i for i in before.split()]
                    self.assertEqual(after.split(), want)

    def test_an_error_must_be_in_a_theory_that_the_lemma_depends_on(self):
        entry = {"id": "x", "description": "", "file": "Agentic_Checks.thy", "find": "\nend\n", "replace": "\n\nend\n"}
        entry["caught_by"] = "selected_buffers_held"
        with tempfile.TemporaryDirectory() as tmp, self.assertRaisesRegex(planted.PlantError, "does not depend"):
            planted.prepare(Path(tmp) / "out", {"theory": [entry]})

    def test_shards_cover_every_error_once(self):
        data = planted.load()
        built = sorted(e["id"] for kind in ("theory", "audit") for e in data[kind])
        parts = [planted.shard(data, f"{i}/3") for i in (1, 2, 3)]
        self.assertEqual(sorted(e["id"] for p in parts for kind in p.values() for e in kind), built)
        parts = [planted.shard(data, f"{i}/3", ("c",))["c"] for i in (1, 2, 3)]
        self.assertEqual(sorted(e["id"] for p in parts for e in p), sorted(e["id"] for e in data["c"]))

    def test_bad_shards_are_rejected(self):
        for spec in ("0/3", "4/3", "1", "a/b", "1/0", "2/2"):
            with self.subTest(spec=spec), self.assertRaises(planted.PlantError):
                planted.shard(DATA, spec)

    def test_workflow_runs_every_shard(self):
        for name, command in {"isabelle.yml": "planted", "refinement.yml": "planted-c"}.items():
            with self.subTest(workflow=name):
                workflow = (planted.ROOT / ".github" / "workflows" / name).read_text(encoding="utf-8")
                count = int(re.search(rf"isabelle\.sh {command} \$\{{\{{ matrix\.shard \}}\}}/(\d+)", workflow)[1])
                listed = re.search(r"shard: \[([\d, ]+)\]", workflow)[1]
                self.assertEqual([int(i) for i in listed.split(",")], list(range(1, count + 1)))

    def test_text_to_replace_must_be_unique(self):
        for find in ("absent", "lemma"):
            with self.assertRaises(planted.PlantError):
                planted.plant(THEORY, {"id": "x", "find": find, "replace": ""})

    def test_caught(self):
        self.assertEqual(self.judge("Finished Planted_baseline (0:00:01)\n" + _error(4)), [])

    def test_not_caught(self):
        problems = self.judge("Finished Planted_baseline (0:00:01)\nFinished Planted_two (0:00:01)\n")
        self.assertIn("NOT CAUGHT", problems[0])

    def test_audit_errors_must_be_accepted_by_isabelle_and_caught_by_the_audit(self):
        ok = "Finished Planted_baseline (0:00:01)\n"
        data = {"audit": [{"id": "ml", "description": "", "file": "Agentic_Model.thy", "find": "\nend", "replace": ""}]}
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(planted.judge(self.dir, ok + "Finished Planted_ml (0:00:01)\n", data), [])
            self.assertIn("did not accept", planted.judge(self.dir, ok + "Planted_ml FAILED\n", data)[0])
            entry = data["audit"][0] | {"caught_by": "'ML_val' is not on the list"}
            entry["replace"] = "\nML_val \\<open>1\\<close>\nend"
            self.assertEqual(planted.check_audit({"audit": [entry]}), [])
            self.assertIn("expected an error", planted.check_audit({"audit": [entry | {"caught_by": "x"}]})[0])
            self.assertIn("NOT CAUGHT", planted.check_audit({"audit": [entry | {"replace": "\n\nend"}]})[0])
            axiom_entry = data["audit"][0] | {
                "replace": "\naxiomatization x :: nat\nend",
                "caught_by": "forbidden token 'axiomatization'",
            }
            self.assertEqual(planted.check_audit({"audit": [axiom_entry]}), [])

    def test_broken_baseline_fails(self):
        self.assertIn("unchanged theories", self.judge(_error(4))[0])

    def test_wrong_lemma_definition_or_no_result(self):
        ok = "Finished Planted_baseline (0:00:01)\n"
        self.assertIn("expected d_one", self.judge(ok + _error(6))[0])
        self.assertIn("other than a proof", self.judge(ok + _error(2))[0])
        self.assertIn("no result", self.judge(ok)[0])
        self.assertIn("failures were none", self.judge(ok + "Planted_two FAILED\n*** Timeout\n")[0])

    def test_ml_checks_count_only_if_no_lemma_failed(self):
        checks = "theory Agentic_Checks imports T begin\nlemma c: True by simp\nML \\<open> check () \\<close>\nend\n"
        (self.dir / "two" / "Agentic_Checks.thy").write_text(checks, encoding="utf-8")
        failure = _error(3).replace("T.thy", "Agentic_Checks.thy")
        found = planted.failed_lemmas(self.dir, "two", failure)
        self.assertEqual(found, ({"check_statement"}, []))
        self.assertEqual(planted.failed_lemmas(self.dir, "two", failure + _error(4)), ({"d_one"}, []))

    def test_error_in_non_lemma_command_is_not_blamed_on_previous_lemma(self):
        src = THEORY.replace("end\n", "ML \\<open> fail \\<close>\nend\n")
        (self.dir / "two" / "T.thy").write_text(src, encoding="utf-8")
        self.assertEqual(planted.failed_lemmas(self.dir, "two", _error(7)), (set(), ["T.thy:7"]))

    def test_error_before_first_command_does_not_crash(self):
        (self.dir / "two" / "T.thy").write_text("(* bad header *)\n" + THEORY, encoding="utf-8")
        self.assertEqual(planted.failed_lemmas(self.dir, "two", _error(1)), (set(), ["T.thy:1"]))

    def test_an_edit_can_name_its_own_file(self):
        first = {"find": "a", "replace": "b"}
        second = {"file": "U.thy", "find": "c", "replace": "d"}
        entry = {"id": "x", "file": "T.thy", "edit": [first, second]}
        self.assertEqual(planted.edits_by_file(entry), {"T.thy": [first], "U.thy": [second]})

    def test_plant_applies_multiple_edits_from_entry(self):
        entry = {"id": "multi", "edit": [{"find": "equiv> 1", "replace": "equiv> 2"}, {"find": "d = 1", "replace": "d = 2"}]}
        changed = planted.plant(THEORY, entry)
        self.assertIn("equiv> 2", changed)
        self.assertIn("d = 2", changed)

    def test_ci_runs_when_the_code_it_uses_changes(self):
        used = {
            Path(m.__file__).resolve().relative_to(planted.ROOT).as_posix()
            for m in list(sys.modules.values())
            if getattr(m, "__file__", None)
            and Path(m.__file__).resolve().is_relative_to(planted.ROOT / "proofs")
            and "tests" not in Path(m.__file__).parts
        } - {"proofs/lint.py", "proofs/layout.py", "proofs/libsel4.py"}  # loaded by their own tests, and not run by the Isabelle jobs
        self.assertIn("proofs/prover/extraction.py", used)
        theories = {p.relative_to(planted.ROOT).as_posix() for p in planted.THEORIES.glob("*.thy")}
        needs = {
            "isabelle": {*used, "proofs/statements.py", "proofs/statements/thm-12.txt"},
            "planted": {"proofs/planted.py", "proofs/audit.py", "proofs/prover/extraction.py"}
            | {"proofs/planted_errors.toml", "proofs/theories/ROOT", "scripts/isabelle.sh"}
            | theories,
            "planted_c": {"proofs/planted.py", "proofs/audit.py", "proofs/ml_guard.py", "proofs/planted_errors.toml"}
            | {"proofs/prover/extraction.py", "scripts/isabelle.sh", "sandbox/monitor/src/core.c"}
            | {p.relative_to(planted.ROOT).as_posix() for p in planted.REFINEMENT.rglob("*.thy")},
            "calls": {"proofs/libsel4.py", "sel4/tutorials-manifest.xml", "proofs/planted.py", "proofs/audit.py", "proofs/ml_guard.py", "proofs/planted_errors.toml"}
            | {"proofs/prover/extraction.py", "scripts/isabelle.sh", "sandbox/monitor/src/serve.c"}
            | {p.relative_to(planted.ROOT).as_posix() for p in planted.CALLS.rglob("*.thy")},
        }
        for part, paths in needs.items():
            for path in sorted(paths):
                with self.subTest(part=part, path=path):
                    self.assertTrue(ci_plan.plan([path])[part])


class CTests(unittest.TestCase):
    """Errors in the C code and the proofs about it."""

    PROOF = {
        "id": "proof", "description": "", "file": "Agentic_C_Runs.thy", "caught_by": "check_c_monitor_confined",
        "find": '"c_works e c c\' \\<longleftrightarrow> plat_ok (c_plat c)"',
        "replace": '"c_works e c c\' \\<longleftrightarrow> True"',
    }  # fmt: skip
    CODE = {
        "id": "code", "description": "", "file": "core.c", "caught_by": "narrow_matches",
        "find": "    if ((rights & ~c->issued) != 0) {", "replace": "    if (false) {",
    }  # fmt: skip

    def prepare(self, *entries: dict) -> Path:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        out = Path(tmp.name) / "out"
        planted.prepare_c(out, {"c": list(entries)})
        return out

    def test_an_error_in_a_proof_reuses_the_c_code(self):
        out = self.prepare(self.PROOF)
        self.assertFalse((out / planted.CODE_BASELINE).exists())
        self.assertFalse(list(out.rglob("core.c")))
        self.assertFalse(list(out.rglob("Agentic_C_Monitor.thy")))
        roots = [p.read_text(encoding="utf-8") for p in out.glob("*/ROOT")]
        self.assertEqual(sum("= Agentic_seL4_C_Base +" in r for r in roots), 1)
        self.assertIn("longleftrightarrow> True", (out / "proof" / "Agentic_C_Runs.thy").read_text(encoding="utf-8"))
        checks = (out / "proof" / "Agentic_C_Checks.thy").read_text(encoding="utf-8")
        self.assertIn('String.isPrefix "Planted_" s', checks)

    def test_an_error_in_the_code_is_built_with_everything_that_depends_on_it(self):
        out = self.prepare(self.CODE)
        self.assertFalse((out / planted.BASELINE).exists())
        original = (planted.MONITOR_C / "src" / "core.c").read_text(encoding="utf-8")
        for name, changed in {"code": True, planted.CODE_BASELINE: False}.items():
            source = (out / name / "monitor" / "src" / "core.c").read_text(encoding="utf-8")
            self.assertEqual(source != original, changed)
            self.assertIn("= AutoCorres2_Main +", (out / name / "ROOT").read_text(encoding="utf-8"))
            theories = {p.stem: p.read_text(encoding="utf-8") for p in (out / name).glob("*.thy")}
            for theory, text in theories.items():
                for imported in planted._IMPORTS_RE.search(planted.mask_source(text)[0])[1].split():
                    self.assertFalse(imported.startswith("Agentic_seL4_C_"), f"{theory}: {imported}")
                    if imported.startswith("Agentic_C_"):
                        self.assertIn(imported, theories)
            for file in re.findall(r'_C_file "([^"]+)"', theories["Agentic_C_Monitor"]):
                self.assertTrue((out / name / file).is_file(), file)

    def test_both_unchanged_copies_must_build(self):
        out = self.prepare(self.PROOF, self.CODE)
        for log in ("Finished Planted_baseline (0:00:01)\n", "Finished Planted_baseline_code (0:00:01)\n"):
            self.assertIn("did not build", planted.judge_c(out, log, {"c": [self.PROOF, self.CODE]})[0])

    def test_unknown_files_are_rejected(self):
        with self.assertRaisesRegex(planted.PlantError, "no file"):
            self.prepare(self.CODE | {"file": "platform_sel4.c"})


class CallsTests(unittest.TestCase):
    """Errors in the C code that makes the kernel calls."""

    ENTRY = {
        "id": "grant", "description": "", "file": "platform_sel4.c", "caught_by": "rights",
        "find": "seL4_CapRights_new(1, 0, 0, 1)", "replace": "seL4_CapRights_new(1, 1, 0, 1)",
    }  # fmt: skip

    def prepare(self, *entries: dict) -> Path:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        out = Path(tmp.name) / "out"
        planted.prepare_calls(out, {"calls": list(entries)})
        return out

    def test_only_the_planted_copy_has_the_error(self):
        out = self.prepare(self.ENTRY)
        self.assertEqual((out / "ROOTS").read_text(encoding="utf-8").split(), ["grant", planted.BASELINE])
        original = (planted.MONITOR_C / "src" / "platform_sel4.c").read_text(encoding="utf-8")
        for name, changed in {"grant": True, planted.BASELINE: False}.items():
            source = (out / name / "sandbox" / "monitor" / "src" / "platform_sel4.c").read_text(encoding="utf-8")
            self.assertEqual(source != original, changed)

    def test_a_session_finds_every_file_that_it_reads_in_its_copy(self):
        out = self.prepare(self.ENTRY, self.ENTRY | {"id": "serve", "file": "serve.c", "caught_by": "answer_calls",
                                                     "find": "MAX_ARGS 4u", "replace": "MAX_ARGS 5u"})
        for theory in out.rglob("*.thy"):
            text = theory.read_text(encoding="utf-8")
            self.assertNotIn("Agentic_seL4_Platform_C.", text)
            for path in re.findall(r'_C_(?:file|include_dir) "([^"]+)"', text):
                self.assertFalse(path.startswith(".."), path)
                self.assertTrue((theory.parent / path).exists(), path)
        listed = (out / "serve" / "ROOT").read_text(encoding="utf-8").split("  theories\n")[1].split()
        self.assertEqual(listed, ["Agentic_Serve_Calls"])

    def test_an_error_in_sel4s_library_goes_into_its_copy(self):
        entry = self.ENTRY | {"id": "library", "file": "libsel4.c", "caught_by": "mint_passes",
                              "find": "seL4_SetMR(5, badge)", "replace": "seL4_SetMR(6, badge)"}
        source = (self.prepare(entry) / "library" / "libsel4" / "libsel4.c").read_text(encoding="utf-8")
        self.assertIn("seL4_SetMR(6, badge)", source)

    def test_an_error_in_a_tool_server_goes_into_the_copy_that_the_proof_reads(self):
        out = self.prepare(self.ENTRY | {"id": "server", "file": "sanitiser/tool.c", "caught_by": "sanitiser_close",
                                         "find": "AWS_KEY_LENGTH 20u", "replace": "AWS_KEY_LENGTH 21u"})
        for name, changed in {"server": True, planted.BASELINE: False}.items():
            wrapper = out / name / "sanitiser.c"
            [included] = re.findall(r'^#include "([^"]+)"', wrapper.read_text(encoding="utf-8"), re.MULTILINE)
            self.assertFalse(included.startswith(".."), included)
            self.assertEqual("21u" in (wrapper.parent / included).read_text(encoding="utf-8"), changed)

    def test_unknown_files_and_lemmas_are_rejected(self):
        with self.assertRaisesRegex(planted.PlantError, "no file"):
            self.prepare(self.ENTRY | {"file": "other.c"})
        with self.assertRaisesRegex(planted.PlantError, "no theory"):
            self.prepare(self.ENTRY | {"caught_by": "nothing"})


if __name__ == "__main__":
    unittest.main()
