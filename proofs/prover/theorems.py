"""The project's own proved theorems as proof obligations, for metric AI1.

``benchmarks/proving/theorem_suite.toml`` selects the theorems that
``project/plan.toml`` marks as proved. Each one is cut out of its theory in the
way that ``holdout.py`` cuts out a held-out lemma: a proof may use what the
theory and its imports state before the theorem, and nothing stated later,
including the theorem and its recorded proof.

The theorems about the C code are left out, because the prover checks proofs in a
session without AutoCorres2.
"""

from __future__ import annotations

import tomllib
from pathlib import Path

from .extraction import extract_premises
from .holdout import _with_header, cut_theory
from .library import _HEADER_RE, _IMPORT_RE, PROJECT_DIR, ROOT, LibraryError
from .orchestrator import PROJECT_SESSION, Obligation
from .retrieval import PremiseIndex

KIND = "project-theorems"
PLAN = ROOT / "project" / "plan.toml"


def _imports(raw: str) -> list[str]:
    header = _HEADER_RE.search(raw)
    return [a or b for a, b in _IMPORT_RE.findall(header.group("imports"))] if header else []


def _closure(names: list[str], theories: Path) -> list[str]:
    """The project theories that ``names`` import, directly or not, and ``names`` themselves."""
    found: list[str] = []
    waiting = list(names)
    while waiting:
        name = waiting.pop()
        path = theories / f"{name}.thy"
        if name not in found and path.is_file():
            found.append(name)
            waiting += _imports(path.read_text(encoding="utf-8"))
    return sorted(found)


def obligations(plan: Path = PLAN, theories: Path = PROJECT_DIR) -> list[Obligation]:
    """One obligation for each theorem in ``theories`` that the plan marks as proved."""
    with open(plan, "rb") as f:
        entries = [
            t
            for t in tomllib.load(f).get("theorem", [])
            if t.get("status") == "proved" and (theories / f"{t['theory']}.thy").is_file()
        ]
    if not entries:
        raise LibraryError(f"no proved theorem in {plan}")
    found = []
    for entry in entries:
        raw = (theories / f"{entry['theory']}.thy").read_text(encoding="utf-8")
        lemma = cut_theory(raw, entry["name"])
        theory = "Auto_" + entry["id"].replace("-", "_")
        names = _imports(raw)
        imports = " ".join(
            f'"{PROJECT_SESSION}.{name}"' if (theories / f"{name}.thy").is_file() else f'"{name}"' for name in names
        )
        visible = extract_premises(theory, lemma.prefix, f"{theory}.thy")
        for name in _closure(names, theories):
            path = theories / f"{name}.thy"
            visible += extract_premises(name, path.read_text(encoding="utf-8"), path.name)
        found.append(
            Obligation(
                id=entry["id"],
                name=entry["name"],
                theory=theory,
                statement=lemma.statement,
                difficulty=lemma.difficulty,
                theory_prefix=_with_header(lemma.prefix, theory, imports),
                dynamic_policy=bool(entry.get("dynamic_policy", False)),
                witness=entry.get("witness"),
                reviewed_prefix=True,
                premises=PremiseIndex(visible),
                recorded_proof=lemma.proof,
            )
        )
    return found
