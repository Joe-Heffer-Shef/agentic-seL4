#!/usr/bin/env python3
"""Plant deliberate errors in the monitor's C code and confirm that a host test catches each.

A test that still passes with a broken monitor does not test that part of it.
planted_errors.toml lists the errors, each with the test that must fail. `make test` runs this.
"""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "proofs"))

from planted import PlantError, plant  # noqa: E402

REGISTER = Path(__file__).with_name("planted_errors.toml")


def run(tests: set[str], error: dict | None = None) -> str:
    """The output of these tests on a copy of the sources, with the error in it."""
    with tempfile.TemporaryDirectory(prefix="planted_") as tmp:
        sandbox = Path(tmp) / "sandbox"
        shutil.copytree(ROOT / "sandbox", sandbox, ignore=shutil.ignore_patterns("__pycache__"))
        if error:
            path = sandbox / error["file"]
            path.write_text(plant(path.read_text(encoding="utf-8"), error), encoding="utf-8")
        output = ""
        for file in sorted({test.split(":")[0] for test in tests}):
            names = [arg for test in sorted(tests) if test.startswith(f"{file}:") for arg in ("-k", test.split(":")[1])]
            result = subprocess.run([sys.executable, "-m", "unittest", *names, str(sandbox / "tests" / file)],
                                    cwd=tmp, capture_output=True, text=True, timeout=300)
            output += result.stdout + result.stderr
        return output


def problem(error: dict, output: str) -> str | None:
    test = error["caught_by"].split(":")[1]
    # A failed assertion, and not a copy that does not compile.
    if re.search(rf"^FAIL: {test} ", output, re.MULTILINE):
        return None
    if re.search(r"^OK$", output, re.MULTILINE):
        return f"{error['id']}: NOT CAUGHT: {error['description']}"
    return f"{error['id']}: expected {test} to fail, but the output was:\n{output}"


def main() -> int:
    errors = tomllib.loads(REGISTER.read_text(encoding="utf-8"))["error"]
    tests = {error["caught_by"] for error in errors}
    try:
        with ThreadPoolExecutor(max_workers=os.cpu_count()) as pool:
            unchanged = pool.submit(run, tests)
            outputs = list(pool.map(lambda error: run({error["caught_by"]}, error), errors))
    except PlantError as e:
        print(f"error: {e}", file=sys.stderr)
        return 1
    ran = sum(int(n) for n in re.findall(r"^Ran (\d+) test", unchanged.result(), re.MULTILINE))
    if ran != len(tests) or re.search(r"^(FAIL|ERROR|FAILED)\b", unchanged.result(), re.MULTILINE):
        print(f"error: the tests do not pass on the unchanged code:\n{unchanged.result()}", file=sys.stderr)
        return 1
    problems = [p for error, output in zip(errors, outputs) if (p := problem(error, output))]
    for p in problems:
        print(f"error: {p}", file=sys.stderr)
    print(f"{len(errors) - len(problems)} of {len(errors)} planted errors were caught")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
