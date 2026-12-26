"""Tests for the checks on raw performance results."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "sandbox"))

import results  # noqa: E402

CONFIG = results.load_configurations()


def valid() -> dict:
    return {
        "benchmark": "revoke", "backend": "sel4-hw", "date": "2027-03-01", "commit": "a" * 40,
        "hardware": "test board", "configuration": "release",
        "cases": [{"parameters": {"other_grants": 0, "shared_state": False},
                   "samples": list(range(1, 1001))}],
    }


class ResultsTests(unittest.TestCase):
    def test_valid_run_is_summarised(self):
        self.assertEqual(results.problems(valid(), CONFIG), [])
        self.assertIn("median 500, 99th percentile 990 cycles, 1000 runs", results.summary(valid(), CONFIG)[1])

    def test_unusable_runs_are_rejected(self):
        case = valid()["cases"][0]
        for change in (
            {"benchmark": "other"}, {"backend": "sel4-qemu"}, {"date": "yesterday"}, {"commit": "abc123"},
            {"hardware": " "}, {"cases": []},
            {"cases": [case | {"samples": [1] * 999}]},
            {"cases": [case | {"samples": [0] * 1000}]},
            {"cases": [case | {"parameters": {"other_grants": 2, "shared_state": False}}]},
            {"cases": [case | {"parameters": {"other_grants": False, "shared_state": False}}]},
            {"cases": [case | {"parameters": {"other_grants": 0}}]},
        ):
            self.assertTrue(results.problems(valid() | change, CONFIG), change)

    def test_a_dry_run_is_accepted_only_when_asked_for(self):
        run = valid() | {"backend": "sel4-qemu", "commit": "a" * 40 + "-dirty"}
        self.assertEqual(results.problems(run, CONFIG, dry_run=True), [])
        self.assertTrue(results.problems(run, CONFIG))
        self.assertTrue(results.problems(run | {"backend": "sel4-hw"}, CONFIG, dry_run=True))

    def test_overhead_is_compared_on_the_same_hardware_only(self):
        def call(backend: str, hardware: str, sample: int) -> dict:
            return valid() | {"benchmark": "tool-call", "backend": backend, "hardware": hardware,
                              "cases": [{"parameters": {"message_bytes": 0}, "samples": [sample] * 1000}]}
        lines = results.comparison([call("sel4-hw", "a", 100), call("gvisor", "a", 250), call("container", "b", 9),
                                    call("sel4-qemu", "a", 1), valid()])
        self.assertEqual(len(lines), 2)
        self.assertIn("gvisor (release), 0 bytes: 2.50 times", lines[1])
        self.assertEqual(results.comparison([call("gvisor", "a", 250)]), [])

    def test_every_metric_with_a_method_has_a_benchmark(self):
        self.assertEqual({b["metric"] for b in CONFIG["benchmark"]}, {"P1", "P2"})


if __name__ == "__main__":
    unittest.main()
