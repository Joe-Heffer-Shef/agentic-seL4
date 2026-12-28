"""Check the two sessions that may import a library.

``proofs/afp/`` may use a single theory of one approved AFP entry, and
``proofs/integrity/`` may use seL4's own access-control proofs. It also reads the list of
kernel calls and the description of the agent's image in ``proofs/calls/``, theories of this project. This rejects any other
import, any other session and any theory or option that is not on the lists below.
``scripts/isabelle.sh`` fixes the versions. docs/spec/proofs.md has the conditions for
an import.
"""

from __future__ import annotations

import re
import sys
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from prover.extraction import mask_source  # noqa: E402

LIBRARY_FILE = "Abstract_BD_Security.thy"
_DESCRIPTION_RE = re.compile(r'(?<=\bdescription)\s+"[^"]*"')
_HEADER_RE = re.compile(r"\btheory\s+(\S+)\s+imports\s+(.*?)\s+begin\b", re.DOTALL)
_DIGEST_RE = re.compile(rf"[0-9a-f]{{64}}  {re.escape(LIBRARY_FILE)}\n")


@dataclass(frozen=True)
class Session:
    # What each theory imports.
    theories: dict[str, str]
    # The whole of ROOT, apart from comments, white space and the description.
    root: str
    other_files: tuple[str, ...] = ()


SESSIONS = {
    "afp": Session(
        theories={
            "Agentic_BD_Security": "Agentic_seL4.Agentic_Confidentiality "
            "Bounded_Deducibility_Security.Abstract_BD_Security",
        },
        root="session Agentic_seL4_AFP = Agentic_seL4 + description options [timeout = 300] "
        "sessions Bounded_Deducibility_Security theories Agentic_BD_Security",
        other_files=("reviewed.sha256",),
    ),
    "integrity": Session(
        theories={
            "Agentic_Integrity": "Access.ArchADT_AC Agentic_seL4.Agentic_Integrity_Policy",
            "Agentic_Monitor_Calls": "Agentic_Integrity ../calls/Agentic_Kernel_Calls",
            "Agentic_Monitor_Plan": "Agentic_Monitor_Calls",
            "Agentic_Start_Up": "Agentic_Monitor_Plan ../calls/Agentic_Agent_Layout",
        },
        root="session Agentic_seL4_Integrity = Access + description options [timeout = 1800] "
        "sessions Agentic_seL4 directories ../calls theories Agentic_Integrity Agentic_Monitor_Calls "
        "Agentic_Monitor_Plan Agentic_Start_Up",
    ),
}


def import_errors(root: Path) -> list[str]:
    errors = []
    for name, session in SESSIONS.items():
        directory = root / "proofs" / name
        if directory.is_dir():
            errors.extend(_session_errors(directory, f"proofs/{name}", session))
    return errors


def _session_errors(directory: Path, name: str, session: Session) -> list[str]:
    allowed = {"README.md", "ROOT", *(f"{theory}.thy" for theory in session.theories), *session.other_files}
    errors = [
        f"{name}/{path.relative_to(directory)}: this file is not allowed here"
        for path in sorted(directory.rglob("*"))
        if path.relative_to(directory).as_posix() not in allowed
    ]
    missing = sorted(file for file in allowed if not (directory / file).is_file())
    if missing:
        return errors + [f"{name}/{file} is missing" for file in missing]

    root = mask_source((directory / "ROOT").read_text(encoding="utf-8"))[0]
    if " ".join(_DESCRIPTION_RE.sub("", root).replace('"', "").split()) != session.root:
        errors.append(
            f"{name}/ROOT differs from the session that proofs/library_imports.py allows"
        )
    for theory, expected in session.theories.items():
        source = mask_source((directory / f"{theory}.thy").read_text(encoding="utf-8"))[0]
        header = _HEADER_RE.search(source)
        imports = " ".join(header[2].replace('"', "").split()) if header else ""
        if header is None or header[1] != theory or imports != expected:
            errors.append(f"{name}/{theory}.thy: may import only {expected}")
    if "reviewed.sha256" in session.other_files:
        if not _DIGEST_RE.fullmatch(
            (directory / "reviewed.sha256").read_text(encoding="utf-8")
        ):
            errors.append(
                f"{name}/reviewed.sha256 must hold the digest of {LIBRARY_FILE} and nothing else"
            )
    return errors
