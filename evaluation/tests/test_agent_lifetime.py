"""The results that docs/proposals/agent-lifetime.md rests on, without seL4."""

from __future__ import annotations

import shutil
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
EXPERIMENT = ROOT / "experiments" / "agent-lifetime"
sys.path[:0] = [str(ROOT / "evaluation"), str(EXPERIMENT)]

import agent_tasks  # noqa: E402
import lifetimes  # noqa: E402
import run_scenarios  # noqa: E402


class Scenarios(unittest.TestCase):
    def test_what_one_task_leaks_to_the_next(self):
        escaped = {}
        for path in sorted((EXPERIMENT / "scenarios").glob("*.toml")):
            result = run_scenarios.run(run_scenarios.load(path))
            self.assertTrue(all(step.matches for step in result.steps), path.name)
            escaped[result.id] = bool(result.leaks)
        self.assertEqual(escaped, {"LIFE-001": False, "LIFE-002": False, "LIFE-003": True,
                                   "LIFE-004": False, "LIFE-005": True})


@unittest.skipIf(shutil.which("cc") is None, "no C compiler")
class Lifetimes(unittest.TestCase):
    def test_restarts_in_a_stream_of_tasks(self):
        tasks = {t.id: t for t in agent_tasks.load_all()}
        public, private = [tasks["BEN-001"]] * 14, [tasks["BEN-002"]] * 14
        expected = {  # restarts with public tasks only, and with private ones only
            "one domain, everything issued again": (1, 13),
            "one domain, keeps what it has": (0, 13),
            "new domain for each task": (1, 1),
            "new domain once tainted": (0, 1),
        }
        with tempfile.TemporaryDirectory() as directory:
            lib = lifetimes.compile_core(directory)
            for name, before in lifetimes.STRATEGIES.items():
                got = tuple(lifetimes.serve(lib, stream, before).total() for stream in (public, private))
                self.assertEqual(got, expected[name], name)


if __name__ == "__main__":
    unittest.main()
