#!/usr/bin/env python3
"""Plant deliberate errors and confirm that something catches each one.

A proof or test suite that still passes with a broken definition does not
constrain that definition. ``planted_errors.toml`` lists the errors.

Usage:
    planted.py model               run the reference model's tests on each model error
    planted.py audit               run the static audit on each audit error
    planted.py prepare DIR         write one Isabelle session per theory error to DIR
    planted.py judge DIR LOG       check the build log of those sessions
    planted.py prepare-c DIR       as prepare, for errors in the C code and the proofs about it
    planted.py judge-c DIR LOG     as judge, for those
    planted.py prepare-calls DIR   as prepare, for errors in the C code that makes the kernel calls
    planted.py judge-calls DIR LOG as judge, for those

The commands that prepare and judge take ``--shard I/N`` to handle only the I-th of N parts of the
errors. Each part has its own unchanged baseline.

Theories that an error cannot affect are checked once, in sessions named
``Planted_base_N`` that the other sessions build on.

``scripts/isabelle.sh planted`` runs ``prepare``, the build and ``judge``, and
``scripts/isabelle.sh planted-c`` and ``planted-calls`` do the same for the C code.
"""

from __future__ import annotations

import argparse
import ast
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "proofs"))

from audit import _TOP_LEVEL_CMD_RE, CHECK_THEORY, audit  # noqa: E402
from ml_guard import CHECK_THEORIES  # noqa: E402
from prover.extraction import _LEMMA_KINDS, extract_premises, mask_source  # noqa: E402

REGISTER = ROOT / "proofs" / "planted_errors.toml"
THEORIES = ROOT / "proofs" / "theories"
MONITOR = Path("sandbox/model/agentic_model/monitor.py")
SESSION = "Agentic_seL4"
REFINEMENT = ROOT / "proofs" / "refinement"
CALLS = ROOT / "proofs" / "calls"
SANDBOX = ROOT / "sandbox"
MONITOR_C = ROOT / "sandbox" / "monitor"
C_CHECK_THEORY = "Agentic_C_Checks"
BASELINE = "baseline"
CODE_BASELINE = "baseline_code"
BASE_PREFIX = "base_"
CHECK_STATEMENT = "check_statement"
# A broken proof can loop, so give up on a session well before the build job does.
SESSION_TIMEOUT_S = 600
C_SESSION_TIMEOUT_S = 3000  # reading the C code alone can take ten minutes on one thread
# How Agentic_Checks.thy tells the theories of this project from the library.
_IN_PROJECT = 'val in_project = String.isPrefix "Agentic_seL4";'
_IMPORTS_RE = re.compile(r"\bimports\b(.*?)\bbegin\b", re.DOTALL)


class PlantError(ValueError):
    """The register does not match the sources."""


def load(register: Path = REGISTER) -> dict:
    data = tomllib.loads(register.read_text(encoding="utf-8"))
    ids = [e["id"] for kind in ("theory", "audit", "model", "c", "calls") for e in data.get(kind, [])]
    if repeated := {i for i in ids if ids.count(i) > 1}:
        raise PlantError(f"repeated id: {', '.join(sorted(repeated))}")
    for entry_id in ids:
        if not re.fullmatch(r"[a-z][a-z0-9_]*", entry_id) or entry_id in (BASELINE, CODE_BASELINE) or entry_id.startswith(BASE_PREFIX):
            raise PlantError(f"invalid id {entry_id!r}")
    return data


def edits_by_file(entry: dict) -> dict[str, list[dict]]:
    """The edits of a theory error. An edit may name a file other than the entry's."""
    found: dict[str, list[dict]] = {}
    for edit in entry.get("edit") or [entry]:
        found.setdefault(edit.get("file", entry["file"]), []).append(edit)
    return found


def plant(source: str, entry: dict, edits: list[dict] | None = None) -> str:
    for edit in edits or entry.get("edit") or [entry]:
        if (count := source.count(edit["find"])) != 1:
            raise PlantError(f"{entry['id']}: text to replace occurs {count} times, wanted 1: {edit['find']!r}")
        source = source.replace(edit["find"], edit["replace"])
    return source


def shard(data: dict, spec: str, kinds: tuple[str, ...] = ("theory", "audit")) -> dict:
    """The I-th of N parts of the errors of these kinds, for ``spec`` "I/N".

    Errors are dealt out in turn, so that each part gets a similar mix.
    """
    match = re.fullmatch(r"([1-9]\d*)/([1-9]\d*)", spec)
    if not match or (index := int(match[1])) > (count := int(match[2])):
        raise PlantError(f"invalid shard {spec!r}: wanted I/N with 1 <= I <= N")
    built = [(kind, e) for kind in kinds for e in data.get(kind, [])]
    part = built[index - 1 :: count]
    if not part:
        raise PlantError(f"shard {spec} has no errors in it")
    return {kind: [e for k, e in part if k == kind] for kind in kinds}


# ---------------------------------------------------------------------------
# Isabelle
# ---------------------------------------------------------------------------


def theory_of(lemma: str, theories: Path) -> str | None:
    """The theory that states a lemma, if there is exactly one."""
    found = [
        path.stem
        for path in sorted(theories.glob("*.thy"))
        if any(
            p.name == lemma and p.kind in _LEMMA_KINDS
            for p in extract_premises(path.stem, path.read_text(encoding="utf-8"), path.stem)
        )
    ]
    return found[0] if len(found) == 1 else None


def _theory_imports(theory: str, theories: Path) -> set[str]:
    """Transitively imported project theories, including ``theory`` itself."""
    seen: set[str] = set()
    stack = [theory]
    while stack:
        name = stack.pop()
        if name in seen:
            continue
        path = theories / f"{name}.thy"
        if not path.exists():
            continue
        seen.add(name)
        masked = mask_source(path.read_text(encoding="utf-8"))[0]
        if match := _IMPORTS_RE.search(masked):
            for imp in match.group(1).split():
                stem = imp.rsplit(".", 1)[-1]
                if stem not in seen and (theories / f"{stem}.thy").exists():
                    stack.append(stem)
    return seen


def target_theory(kind: str, entry: dict, theories: Path) -> str | None:
    """The single root theory needed to judge a planted error, if narrower than ROOT."""
    checks_exists = (theories / f"{CHECK_THEORY}.thy").exists()
    if kind == "theory":
        if entry["caught_by"] == CHECK_STATEMENT:
            return CHECK_THEORY if checks_exists else None
        return theory_of(entry["caught_by"], theories)
    if kind == "audit" and checks_exists:
        edited = {Path(f).stem for f in edits_by_file(entry)}
        if edited <= _theory_imports(CHECK_THEORY, theories):
            return CHECK_THEORY
    return None


class _Bases:
    """Sessions of unchanged theories, each built once and shared by the planted errors.

    Each has as its parent the largest other base that it contains, so a theory is
    checked again only where it is changed, or depends on a theory that is.
    """

    def __init__(self, wanted: list[frozenset[str]]):
        self.sets = sorted({w for w in wanted if w}, key=lambda w: (len(w), sorted(w)))

    def name(self, theories: frozenset[str]) -> str:
        return f"{BASE_PREFIX}{self.sets.index(theories) + 1}"

    def parent(self, theories: frozenset[str]) -> frozenset[str]:
        """The largest base inside a set of theories, or no theories."""
        return max((b for b in self.sets if b < theories), key=len, default=frozenset())

    def session_of(self, theory: str, base: frozenset[str]) -> str:
        """The session that checks ``theory``, for a session built on ``base``."""
        while theory in (above := self.parent(base)):
            base = above
        return f"Planted_{self.name(base)}"


def _qualify_imports(source: str, base: frozenset[str], bases: _Bases) -> str:
    """Take the imports that are in ``base`` from the sessions that check them."""
    match = _IMPORTS_RE.search(mask_source(source)[0])
    if not match:
        raise PlantError("a theory has no imports")
    start, end = match.span(1)
    imports = re.sub(
        r"[\w.]+",
        lambda m: f"{bases.session_of(m[0], base)}.{m[0]}" if m[0] in base else m[0],
        source[start:end],
    )
    return source[:start] + imports + source[end:]


def _write_session(
    target: Path, sources: dict[str, str], listed: list[str], base: frozenset[str], bases: _Bases, root: str
) -> None:
    """Write a session that checks ``sources`` on top of the theories in ``base``."""
    target.mkdir(parents=True)
    for theory, source in sources.items():
        if base:
            source = _qualify_imports(source, base, bases)
        if theory == CHECK_THEORY:
            # The theories are in several sessions here, not in one.
            if source.count(_IN_PROJECT) != 1:
                raise PlantError(f"{CHECK_THEORY}.thy no longer has {_IN_PROJECT!r}")
            source = source.replace(_IN_PROJECT, 'val in_project = String.isPrefix "Planted_";')
        (target / f"{theory}.thy").write_text(source, encoding="utf-8")
    parent = f"Planted_{bases.name(base)}" if base else "HOL"
    text, renamed = re.subn(rf"\bsession {SESSION} = HOL\b", f"session Planted_{target.name} = {parent}", root)
    text, timed = re.subn(r"\btimeout = \d+", f"timeout = {SESSION_TIMEOUT_S}", text)
    if (renamed, timed) != (1, 1):
        raise PlantError("proofs/theories/ROOT no longer has the expected session and timeout")
    text, trimmed = re.subn(r"(?<=\n  theories\n)(?:    \w+\n)+", "".join(f"    {t}\n" for t in listed), text)
    if trimmed != 1:
        raise PlantError("proofs/theories/ROOT no longer has one list of theories")
    (target / "ROOT").write_text(text, encoding="utf-8")


def prepare(directory: Path, data: dict, theories: Path = THEORIES) -> None:
    """Write the sessions to build: the bases, the unchanged theories and one for each error."""
    root = (theories / "ROOT").read_text(encoding="utf-8")
    sources = {path.stem: path.read_text(encoding="utf-8") for path in sorted(theories.glob("*.thy"))}
    needs = {theory: frozenset(_theory_imports(theory, theories)) for theory in sources}
    # name -> (changed theories, the theories to list, the unchanged theories to share)
    sessions: dict[str, tuple[dict[str, str], list[str], frozenset[str]]] = {}
    for kind in ("theory", "audit"):
        for entry in data.get(kind, []):
            changed = {}
            for file, edits in edits_by_file(entry).items():
                changed[Path(file).stem] = plant((theories / file).read_text(encoding="utf-8"), entry, edits)
            # Theories after the one that must catch the error cannot change the result.
            last = target_theory(kind, entry, theories)
            listed = [last] if last else list(sources)
            wanted = frozenset().union(*(needs[t] for t in listed))
            if not changed.keys() <= wanted:
                raise PlantError(f"{entry['id']}: {last} does not depend on the theory with the error")
            shared = frozenset(t for t in wanted if not needs[t] & changed.keys())
            sessions[entry["id"]] = (changed, listed, shared)
    bases = _Bases([shared for _, _, shared in sessions.values()])
    everything = frozenset(sources)
    sessions[BASELINE] = ({}, list(sources), bases.parent(everything))
    for base in bases.sets:
        sessions[bases.name(base)] = ({}, sorted(base), bases.parent(base))
    for name, (changed, listed, shared) in sessions.items():
        wanted = frozenset().union(*(needs[t] for t in listed)) - shared
        checked = {t: changed.get(t, sources[t]) for t in sorted(wanted)}
        _write_session(directory / name, checked, [t for t in listed if t in wanted], shared, bases, root)
    (directory / "ROOTS").write_text("\n".join(sessions) + "\n", encoding="utf-8")


# ---------------------------------------------------------------------------
# The C code and the proofs about it
# ---------------------------------------------------------------------------


def _write_c_session(
    target: Path, sources: dict[str, str], listed: list[str], parent: str, imports: str = "  sessions\n    Agentic_seL4\n"
) -> None:
    target.mkdir(parents=True, exist_ok=True)
    for theory, source in sources.items():
        if theory == C_CHECK_THEORY:
            if source.count(_IN_PROJECT) != 1:
                raise PlantError(f"{C_CHECK_THEORY}.thy no longer has {_IN_PROJECT!r}")
            both = 'String.isPrefix "Agentic_seL4" s orelse String.isPrefix "Planted_" s'
            source = source.replace(_IN_PROJECT, f"fun in_project s = {both};")
        (target / f"{theory}.thy").write_text(source, encoding="utf-8")
    (target / "ROOT").write_text(
        f"session Planted_{target.name} = {parent} +\n  options [timeout = {C_SESSION_TIMEOUT_S}]\n"
        f"{imports}  theories\n" + "".join(f"    {t}\n" for t in listed),
        encoding="utf-8",
    )


def prepare_c(directory: Path, data: dict, refinement: Path = REFINEMENT, monitor: Path = MONITOR_C) -> None:
    """Write the sessions for errors in the C code and the proofs about it.

    An error in a theory of ``proof/`` leaves the abstracted C code alone, so its session
    builds on ``Agentic_seL4_C_Base``, and on shared bases as in ``prepare``. Any other
    error needs the C code to be read again. Its session does that and all that follows.
    """
    paths = {path.stem: path for path in sorted(refinement.rglob("*.thy"))}
    proofs = {t: p.read_text(encoding="utf-8") for t, p in paths.items() if p.parent.name == "proof"}
    # All the theories side by side, to be checked in one session.
    flat = directory / "sources"
    flat.mkdir(parents=True)
    for theory, path in paths.items():
        source = re.sub(r"\bAgentic_seL4_C_\w+\.(?=Agentic_C_)", "", path.read_text(encoding="utf-8"))
        (flat / path.name).write_text(source.replace('"../../sandbox/monitor/', '"monitor/'), encoding="utf-8")
    everything = {t: (flat / f"{t}.thy").read_text(encoding="utf-8") for t in paths}
    needs = {t: frozenset(_theory_imports(t, flat)) for t in paths}

    shallow: dict[str, tuple[dict[str, str], list[str], frozenset[str]]] = {}
    deep: dict[str, tuple[dict[str, str], str, str]] = {}
    code = (monitor / "src" / "core.c").read_text(encoding="utf-8")
    for entry in data.get("c", []):
        caught_by = entry["caught_by"]
        last = C_CHECK_THEORY if caught_by == CHECK_STATEMENT else theory_of(caught_by, flat)
        if last is None:
            raise PlantError(f"{entry['id']}: no theory, or more than one, has a lemma {caught_by}")
        edits = edits_by_file(entry)
        changed_code = plant(code, entry, edits.pop("core.c")) if "core.c" in edits else code
        if unknown := [f for f in edits if Path(f).stem not in paths]:
            raise PlantError(f"{entry['id']}: no file {unknown[0]} in proofs/refinement/")
        if changed_code == code and all(Path(f).stem in proofs for f in edits):
            changed = {Path(f).stem: plant(proofs[Path(f).stem], entry, e) for f, e in edits.items()}
            wanted = needs[last] & proofs.keys()
            if not changed.keys() <= wanted:
                raise PlantError(f"{entry['id']}: {last} does not depend on the theory with the error")
            shallow[entry["id"]] = (changed, [last], frozenset(t for t in wanted if not needs[t] & changed.keys()))
        else:
            changed = {Path(f).stem: plant(everything[Path(f).stem], entry, e) for f, e in edits.items()}
            deep[entry["id"]] = (changed, last, changed_code)

    bases = _Bases([shared for _, _, shared in shallow.values()])
    if shallow:
        # Only what the errors need. Everything together is checked by scripts/isabelle.sh refinement.
        ends = sorted({listed[0] for _, listed, _ in shallow.values()})
        wanted = frozenset().union(*(needs[t] for t in ends)) & proofs.keys()
        shallow[BASELINE] = ({}, ends, max((b for b in bases.sets if b <= wanted), key=len, default=frozenset()))
        for base in bases.sets:
            shallow[bases.name(base)] = ({}, sorted(base), bases.parent(base))
    for name, (changed, listed, shared) in shallow.items():
        checked = frozenset().union(*(needs[t] for t in listed)) & proofs.keys() - shared
        sources = {t: changed.get(t, proofs[t]) for t in sorted(checked)}
        if shared:
            sources = {t: _qualify_imports(s, shared, bases) for t, s in sources.items()}
        parent = f"Planted_{bases.name(shared)}" if shared else "Agentic_seL4_C_Base"
        _write_c_session(directory / name, sources, [t for t in listed if t in checked], parent)

    if deep:
        deep[CODE_BASELINE] = ({}, "", code)
    ends = sorted({last for _, last, _ in deep.values() if last})
    for name, (changed, last, changed_code) in deep.items():
        listed = [last] if last else ends
        checked = frozenset().union(*(needs[t] for t in listed))
        target = directory / name
        shutil.copytree(monitor / "include", target / "monitor" / "include")
        shutil.copytree(refinement / "c-include", target / "c-include")
        (target / "monitor" / "src").mkdir()
        (target / "monitor" / "src" / "core.c").write_text(changed_code, encoding="utf-8")
        _write_c_session(target, {t: changed.get(t, everything[t]) for t in sorted(checked)}, listed, "AutoCorres2_Main")
    shutil.rmtree(flat)
    (directory / "ROOTS").write_text("\n".join([*shallow, *deep]) + "\n", encoding="utf-8")


def prepare_calls(directory: Path, data: dict, calls: Path = CALLS, sandbox: Path = SANDBOX) -> None:
    """Write the sessions for errors in the C code that makes the kernel calls.

    Each reads one C file, with the error in it, and checks the theories up to the lemma
    that must fail. The baseline does the same for the unchanged files.
    """
    directory.mkdir(parents=True, exist_ok=True)
    flat = directory / "sources"
    flat.mkdir()
    for path in calls.rglob("*.thy"):
        source = re.sub(r"\bAgentic_seL4_Platform_C\.(?=Agentic_)", "", path.read_text(encoding="utf-8"))
        source = source.replace('"../../sandbox/', '"sandbox/').replace('"../refinement/', '"refinement/')
        (flat / path.name).write_text(source, encoding="utf-8")

    sessions: dict[str, tuple[dict | None, list[str]]] = {}
    for entry in data.get("calls", []):
        if (last := theory_of(entry["caught_by"], flat)) is None:
            raise PlantError(f"{entry['id']}: no theory, or more than one, has a lemma {entry['caught_by']}")
        sessions[entry["id"]] = (entry, [last])
    sessions[BASELINE] = (None, sorted({last for _, listed in sessions.values() for last in listed}))
    for name, (entry, listed) in sessions.items():
        target = directory / name
        shutil.copytree(calls / "c-include", target / "c-include")
        shutil.copytree(calls / "libsel4", target / "libsel4")
        shutil.copytree(calls.parent / "refinement" / "c-include", target / "refinement" / "c-include")
        for part in ("monitor/src", "monitor/include", "system/src", "system/include", "tools", "network/src", "tests/kernel"):
            shutil.copytree(sandbox / part, target / "sandbox" / part)
        for path in calls.glob("*.c"):
            source = path.read_text(encoding="utf-8").replace('"../../sandbox/', '"sandbox/')
            (target / path.name).write_text(source, encoding="utf-8")
        for file, edits in edits_by_file(entry).items() if entry else ():
            places = {
                "libsel4.c": target / "libsel4",
                "start.c": target / "sandbox" / "system" / "src",
                "remote.c": target / "sandbox" / "network" / "src",
            }
            source = target / "sandbox" / ("tools" if "/" in file else "monitor/src")
            path = places.get(file, source) / file
            if not path.is_file():
                raise PlantError(f"{name}: no file {file} in {path.parent.relative_to(target)}/")
            path.write_text(plant(path.read_text(encoding="utf-8"), entry, edits), encoding="utf-8")
        needed = frozenset().union(*(_theory_imports(t, flat) for t in listed))
        sources = {t: (flat / f"{t}.thy").read_text(encoding="utf-8") for t in sorted(needed)}
        _write_c_session(target, sources, listed, "AutoCorres2_Main", imports="")
    shutil.rmtree(flat)
    (directory / "ROOTS").write_text("\n".join(sessions) + "\n", encoding="utf-8")


def judge_calls(directory: Path, log: str, data: dict) -> list[str]:
    return judge(directory, log, {"theory": data.get("calls", [])})


def judge_c(directory: Path, log: str, data: dict) -> list[str]:
    baselines = [b for b in (BASELINE, CODE_BASELINE) if (directory / b).is_dir()]
    return judge(directory, log, {"theory": data.get("c", [])}, baselines)


def failed_lemmas(directory: Path, name: str, log: str) -> tuple[set[str], list[str]]:
    """Lemmas with an error in a session, and any errors that are not in a lemma.

    The ML checks in a check theory fail whenever a lemma they cover does, so
    they count, as CHECK_STATEMENT, only if no lemma failed.
    """
    lemmas: set[str] = set()
    checks_failed = False
    elsewhere: list[str] = []
    errors = set(re.findall(rf"\(line (\d+) of \"[^\"]*/{name}/(\w+)\.thy\"\)", log))
    for line, theory in sorted((int(n), t) for n, t in errors):
        source = (directory / name / f"{theory}.thy").read_text(encoding="utf-8")
        masked = mask_source(source)[1]
        cmds = [m for m in _TOP_LEVEL_CMD_RE.finditer(masked) if masked.count("\n", 0, m.start()) < line]
        command = cmds[-1] if cmds else None
        if command is None:
            elsewhere.append(f"{theory}.thy:{line}")
            continue
        cmd_kind = command.group().strip()
        if cmd_kind == "ML" and theory in CHECK_THEORIES:
            checks_failed = True
            continue
        before = [p for p in extract_premises(theory, source, theory) if p.line <= line]
        if cmd_kind in _LEMMA_KINDS and before and before[-1].kind in _LEMMA_KINDS:
            lemmas |= {p.name for p in before if p.line == before[-1].line}
        else:
            elsewhere.append(f"{theory}.thy:{line}")
    if checks_failed and not lemmas and not elsewhere:
        lemmas.add(CHECK_STATEMENT)
    return lemmas, sorted(elsewhere)


def judge(directory: Path, log: str, data: dict, baselines: Sequence[str] = (BASELINE,)) -> list[str]:
    """The planted errors that were not caught as expected."""
    finished = set(re.findall(r"^Finished Planted_(\w+)", log, re.MULTILINE))
    failed = set(re.findall(r"^Planted_(\w+) FAILED", log, re.MULTILINE))
    if not finished.issuperset(baselines):
        return ["the unchanged theories did not build, so the other results mean nothing"]
    problems = []
    for entry in data.get("theory", []):
        name, want = entry["id"], entry["caught_by"]
        if name in finished:
            problems.append(f"{name}: NOT CAUGHT: {entry['description']}")
            continue
        if name not in failed:
            problems.append(f"{name}: no result in the build log")
            continue
        lemmas, elsewhere = failed_lemmas(directory, name, log)
        if elsewhere:
            problems.append(f"{name}: broke something other than a proof, at {', '.join(elsewhere)}")
        elif want not in lemmas:
            problems.append(f"{name}: expected {want} to fail, but the failures were {sorted(lemmas) or 'none'}")
        else:
            print(f"ok   {name}: caught by {want}")
    for entry in data.get("audit", []):
        name = entry["id"]
        if name in finished:
            print(f"ok   {name}: accepted by Isabelle, so only the audit catches it")
        else:
            problems.append(f"{name}: Isabelle did not accept this, so it does not show that the audit is needed")
    return problems


# ---------------------------------------------------------------------------
# The static audit
# ---------------------------------------------------------------------------


def check_audit(data: dict, source: Path = ROOT) -> list[str]:
    """The errors that Isabelle accepts and the static audit does not catch."""
    plan = tomllib.loads((source / "project" / "plan.toml").read_text(encoding="utf-8"))
    problems = []
    for entry in [None, *data.get("audit", [])]:
        with tempfile.TemporaryDirectory(prefix="planted_") as tmp:
            root = Path(tmp)
            shutil.copytree(source / "proofs", root / "proofs", ignore=shutil.ignore_patterns("__pycache__"))
            for file, edits in edits_by_file(entry).items() if entry else ():
                path = root / "proofs" / "theories" / file
                path.write_text(plant(path.read_text(encoding="utf-8"), entry, edits), encoding="utf-8")
            result = audit(plan, root)
        if entry is None:
            if not result.ok:
                return ["the unchanged theories fail the audit, so the other results mean nothing"]
            continue
        name, want = entry["id"], entry["caught_by"]
        messages = [
            *result.errors,
            *(f"forbidden token {a.token!r} at {a.file}:{a.line}" for a in result.axioms),
        ]
        if result.ok:
            problems.append(f"{name}: NOT CAUGHT: {entry['description']}")
        elif not any(want in message for message in messages):
            problems.append(f"{name}: expected an error with {want!r}, but the errors were {messages}")
        else:
            print(f"ok   {name}: caught by the audit")
    return problems


# ---------------------------------------------------------------------------
# The reference model
# ---------------------------------------------------------------------------


def run_model_tests(source: str) -> tuple[bool, str]:
    """Run the unit tests and scenarios against a copy of the model."""
    with tempfile.TemporaryDirectory(prefix="planted_") as tmp:
        root = Path(tmp)
        # The runner loads every backend, and the one for seL4 needs the image's description.
        for part in ("sandbox/model", "sandbox/system/capdl", "evaluation"):
            shutil.copytree(ROOT / part, root / part, ignore=shutil.ignore_patterns("__pycache__"))
        (root / MONITOR).write_text(source, encoding="utf-8")
        runs = [
            subprocess.run([sys.executable, *args], cwd=root, capture_output=True, text=True, timeout=120)
            for args in (
                ["-m", "unittest", "discover", "-s", "sandbox/model/tests"],
                ["evaluation/run_scenarios.py"],
            )
        ]
    return all(r.returncode == 0 for r in runs), "\n".join(r.stdout + r.stderr for r in runs)


def failed_checks(output: str) -> set[str]:
    """Unit tests and scenarios that failed."""
    return set(re.findall(r"^(?:FAIL|ERROR): (\w+)", output, re.MULTILINE)) | set(
        re.findall(r"^FAIL ([A-Z]+-\d+)", output, re.MULTILINE)
    )


def check_model(data: dict) -> list[str]:
    source = (ROOT / MONITOR).read_text(encoding="utf-8")
    ok, output = run_model_tests(source)
    if not ok:
        return [f"the unchanged model fails its tests, so the other results mean nothing:\n{output}"]
    entries = data.get("model", [])
    sources = [plant(source, e) for e in entries]
    for changed in sources:
        ast.parse(changed)
    problems = []
    with ThreadPoolExecutor(max_workers=4) as pool:
        for entry, (passed, output) in zip(entries, pool.map(run_model_tests, sources)):
            name, want = entry["id"], entry["caught_by"]
            found = failed_checks(output)
            if passed:
                problems.append(f"{name}: NOT CAUGHT: {entry['description']}")
            elif want not in found:
                problems.append(f"{name}: expected {want} to fail, but the failures were {sorted(found)}")
            else:
                print(f"ok   {name}: caught by {want}")
    return problems


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = ap.add_subparsers(dest="command", required=True)
    sub.add_parser("model")
    sub.add_parser("audit")
    p_prepare = sub.add_parser("prepare")
    p_prepare.add_argument("directory", type=Path)
    p_judge = sub.add_parser("judge")
    p_judge.add_argument("directory", type=Path)
    p_judge.add_argument("log", type=Path)
    p_prepare_c = sub.add_parser("prepare-c")
    p_prepare_c.add_argument("directory", type=Path)
    p_judge_c = sub.add_parser("judge-c")
    p_judge_c.add_argument("directory", type=Path)
    p_judge_c.add_argument("log", type=Path)
    p_prepare_calls = sub.add_parser("prepare-calls")
    p_prepare_calls.add_argument("directory", type=Path)
    p_judge_calls = sub.add_parser("judge-calls")
    p_judge_calls.add_argument("directory", type=Path)
    p_judge_calls.add_argument("log", type=Path)
    for parser in (p_prepare, p_judge, p_prepare_c, p_judge_c, p_prepare_calls, p_judge_calls):
        parser.add_argument("--shard", metavar="I/N", help="handle only this part of the errors")
    args = ap.parse_args(argv)
    try:
        data = load()
        if getattr(args, "shard", None):
            kinds = {"c": ("c",), "calls": ("calls",)}.get(args.command.partition("-")[2], ("theory", "audit"))
            data = shard(data, args.shard, kinds)
        if args.command.startswith("prepare"):
            {"prepare-c": prepare_c, "prepare-calls": prepare_calls}.get(args.command, prepare)(args.directory, data)
            return 0
        if args.command.startswith("judge"):
            log = args.log.read_text(encoding="utf-8", errors="replace")
            judged_by = {"judge-c": judge_c, "judge-calls": judge_calls}.get(args.command, judge)
            problems = judged_by(args.directory, log, data)
        elif args.command == "audit":
            problems = check_audit(data)
        else:
            problems = check_model(data)
    except (PlantError, SyntaxError) as e:
        problems = [str(e)]
    for problem in problems:
        print(f"error: {problem}", file=sys.stderr)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
