"""Run the monitor's request loop, serve.c, on the host, with fake_messages.c for the kernel.

It passes each request to the core as it came, and answers with two numbers and no capability.
proofs/calls/ proves the second for any request.
"""

from __future__ import annotations

import shutil
import struct
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_core import CONSTANTS, SANDBOX  # noqa: E402

CC = shutil.which("cc")
MAX_ARGS, TWO_REGISTERS = 4, 2
NO_SPACE, BAD_REQUEST = CONSTANTS["NO_SPACE"], CONSTANTS["BAD_REQUEST"]
REQUEST, RECORD = struct.Struct("=10Q"), struct.Struct("=9Q")  # as in fake_messages.c


class Answer(NamedTuple):
    op: int
    count: int
    args: list[int]
    info: int
    registers: list[int]


@unittest.skipIf(CC is None, "no C compiler")
class RequestLoop(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.program = f"{tmp.name}/serve"
        subprocess.run([CC, "-std=c11", "-Wall", "-Wextra", "-Werror",
                        "-fsanitize=undefined", "-fsanitize-undefined-trap-on-error",
                        *(f"-I{SANDBOX / i}" for i in ("tests/kernel", "monitor/include", "tools/include")),
                        str(SANDBOX / "tests/fake_messages.c"), str(SANDBOX / "monitor/src/serve.c"),
                        "-o", cls.program], check=True)

    def serve(self, *requests):
        """The answers to requests, each a label, a length and what is in the registers."""
        sent = b"".join(REQUEST.pack(op, length, *registers, *[0] * (8 - len(registers)))
                        for op, length, registers in requests)
        done = subprocess.run([self.program], input=sent, capture_output=True, check=True, timeout=10)
        answers = [Answer(row[0], row[1], list(row[2:6]), row[6], list(row[7:]))
                   for row in RECORD.iter_unpack(done.stdout)]
        self.assertEqual(len(answers), len(requests))
        return answers

    def test_the_core_gets_what_was_sent(self):
        registers = [11, 2**64 - 1, 13, 14, 15]
        answers = self.serve(*((100 + n, n, registers) for n in range(MAX_ARGS + 1)))
        for n, answer in enumerate(answers):
            self.assertEqual((answer.op, answer.count), (100 + n, n))
            self.assertEqual(answer.args, registers[:n] + [0] * (MAX_ARGS - n))
            self.assertEqual(answer.registers, [NO_SPACE, 1100 + n])

    def test_a_request_that_is_too_long_never_reaches_the_core(self):
        lengths = range(MAX_ARGS + 1, 128)
        for answer in self.serve(*((7, n, [1] * 8) for n in lengths)):
            self.assertEqual((answer.op, answer.count), (0, 0))
            self.assertEqual(answer.registers, [BAD_REQUEST, 0])

    def test_an_answer_is_two_registers_and_no_capability(self):
        for answer in self.serve((1, 0, []), (2, 4, [1, 2, 3, 4]), (3, 9, [])):
            self.assertEqual(answer.info, TWO_REGISTERS)


if __name__ == "__main__":
    unittest.main()
