"""Tests for reading the benchmark image's output, and for what the host side repeats."""

from __future__ import annotations

import os
import re
import sys
import tempfile
import unittest
from pathlib import Path

BENCHMARKS = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(BENCHMARKS / "sandbox"), str(BENCHMARKS.parent / "sandbox/system/capdl")]

import benchmark  # noqa: E402
import results  # noqa: E402
import run_containers  # noqa: E402
import run_microvm  # noqa: E402
import run_sel4  # noqa: E402

SOURCES = BENCHMARKS / "sandbox" / "sel4"
CONFIG = results.load_configurations()
CLOCK = "clock 54000000 150000000 5400000 151000000 5436000"
GOOD = ["U-Boot 2026.10", "bench revoke", CLOCK, "case 0 0 12 78", "1 2 3 4 5 6 7 8 9 a", "b c",
        "case 0 1 1 255", "ff", "done", "anything"]


def read(lines: list[str]) -> run_sel4.Output:
    return run_sel4.parse("revoke", iter(lines))


def define(name: str) -> int:
    return int(re.search(rf"#define {name} (\d+)", (SOURCES / "bench.h").read_text(encoding="utf-8"))[1])


class ParseTests(unittest.TestCase):
    def test_a_run_is_read(self):
        output = read(GOOD)
        self.assertEqual(output.cases, [(0, 0, list(range(1, 13))), (0, 1, [255])])
        self.assertAlmostEqual(output.hertz, 1.5e9, delta=1e6)

    def test_a_bad_run_is_refused(self):
        def changed(index: int, line: str) -> list[str]:
            return GOOD[:index] + [line] + GOOD[index + 1:]
        for lines, why in (
            (["U-Boot"], "before the benchmark started"),
            (["bench tool-call", *GOOD[2:]], "before the benchmark started"),
            (GOOD[:-2], "ended early"),
            (GOOD[:5], "expected 2 numbers"),
            (changed(5, "b d"), "damaged"),
            (changed(5, "b"), "expected 2 numbers"),
            (changed(5, "b ?"), "expected 2 numbers"),
            (changed(6, "failed state 7"), "check in the image failed: state 7"),
            (changed(6, "cafe"), "unexpected line"),
            (GOOD[:2] + GOOD[3:], "without a result"),
            (GOOD[:3] + ["done"], "without a result"),
        ):
            with self.subTest(why=why, lines=lines), self.assertRaisesRegex(run_sel4.RunFailed, why):
                read(lines)

    def test_a_counter_that_misses_the_kernel_is_refused(self):
        # Four fifths of the second loop at EL2, where the counter stood still.
        for clock in ("clock 54000000 150000000 5400000 30200000 5436000", "clock 54000000 0 5400000 0 5436000"):
            with self.subTest(clock=clock), self.assertRaisesRegex(run_sel4.RunFailed, "cycle counter"):
                read([GOOD[1], clock, *GOOD[3:]])

    def test_lines_are_joined_across_reads_and_silence_ends(self):
        reader, writer = os.pipe()
        try:
            os.write(writer, b"one\r\ntw")
            lines = run_sel4.lines_from(reader, 0.05)
            self.assertEqual(next(lines), "one")
            os.write(writer, b"o\n")
            self.assertEqual(next(lines), "two")
            with self.assertRaisesRegex(run_sel4.RunFailed, "nothing from the image"):
                next(lines)
        finally:
            os.close(reader)
            os.close(writer)


    def test_a_saved_run_is_read(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "pi.log"
            log.write_bytes("\r\n".join(GOOD).encode() + b"\r\n")
            with run_sel4.saved_output(log) as fd:
                output = run_sel4.parse("revoke", run_sel4.lines_from(fd, 1))
            self.assertEqual(output.cases[1], (0, 1, [255]))
            with self.assertRaises(run_sel4.RunFailed), run_sel4.saved_output(log.with_name("none")):
                pass


class ResultTests(unittest.TestCase):
    ABOUT = {"backend": "sel4-hw", "date": "2027-03-01", "commit": "a" * 40, "hardware": "board",
             "configuration": "x"}

    def test_both_benchmarks_give_valid_files(self):
        cycles = list(range(1500, 2500))
        for name, cases in (("revoke", [(1000, 1, cycles)]), ("tool-call", [(4096, 0, cycles)])):
            run = run_sel4.as_result(name, run_sel4.Output(1.5e9, cases), self.ABOUT)
            self.assertEqual(results.problems(run, CONFIG), [])
        self.assertEqual(run["cases"][0]["samples"][0], 1000)  # nanoseconds

    def test_the_image_covers_what_is_to_be_measured(self):
        parameters = {b["id"]: b["parameters"] for b in CONFIG["benchmark"]}
        sizes = re.search(r"other_grants\[\] = \{([\d, ]+)\}", (SOURCES / "revoke.c").read_text(encoding="utf-8"))[1]
        self.assertEqual([int(n) for n in sizes.split(",")], parameters["revoke"]["other_grants"])
        self.assertGreaterEqual(define("BENCH_RUNS"), CONFIG["minimum_runs"])
        self.assertEqual(benchmark.GRANT_SLOTS_HIGH, 1 + parameters["revoke"]["other_grants"][-1])

    def test_the_baselines_do_as_many_runs(self):
        self.assertEqual((run_containers.WARM_UP, run_containers.RUNS), (define("BENCH_WARM_UP"), define("BENCH_RUNS")))
        with self.assertRaises(run_sel4.RunFailed):
            run_containers.parse("0 1 2 3")

    def test_the_microvm_client_is_found_among_other_output(self):
        row = " ".join(["4096"] + ["7"] * run_containers.RUNS)
        text = f"[    0.1] Kernel panic\r\n{row}\r\n{row} 7\nready\n"
        self.assertEqual(run_microvm.sample_lines(text), [row])

    def test_the_microvm_file_system_is_a_valid_archive(self):
        data = run_microvm.archive(b"program")
        size, name_length = int(data[54:62], 16), int(data[94:102], 16)
        self.assertEqual((data[:6], size, data[110:110 + name_length]), (b"070701", 7, b"tool_call\0"))
        self.assertEqual(data[120:127], b"program")
        self.assertIn(b"TRAILER!!!", data)
        self.assertEqual(len(data) % 4, 0)

    def test_a_debug_kernel_is_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            build = Path(directory)
            header = build / "kernel" / "gen_config" / "kernel" / "gen_config.h"
            header.parent.mkdir(parents=True)
            (build / "limits").mkdir()
            (build / "commit").write_text("a" * 40 + "\n")
            (build / "limits" / "limits.txt").write_text("AGENTIC_MAX_SLOTS=256\n")
            header.write_text("#define CONFIG_VERIFICATION_BUILD  1\n#define CONFIG_EXPORT_PMU_USER  1\n")
            commit, text = run_sel4.describe_build(build)
            self.assertEqual(commit, "a" * 40)
            self.assertIn("EXPORT_PMU_USER; monitor limits: AGENTIC_MAX_SLOTS=256", text)
            header.write_text("#define CONFIG_DEBUG_BUILD  1\n")
            with self.assertRaisesRegex(run_sel4.RunFailed, "debug kernel"):
                run_sel4.describe_build(build)


if __name__ == "__main__":
    unittest.main()
