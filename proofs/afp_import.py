"""Check the one session that may import from the Archive of Formal Proofs.

``proofs/afp/`` may use a single theory of one approved entry. This rejects any other
import, any other session and any theory or option that is not on the lists below.
``scripts/isabelle.sh afp`` gives Isabelle only the library file whose digest is in
``reviewed.sha256``. docs/spec/proofs.md has the conditions for an import.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from prover.extraction import mask_source  # noqa: E402

THEORY = "Agentic_BD_Security"
IMPORTS = "Agentic_seL4.Agentic_Declassification Bounded_Deducibility_Security.Abstract_BD_Security"
LIBRARY_FILE = "Abstract_BD_Security.thy"
# The whole of ROOT, apart from comments, white space and the description.
SESSION = (
    "session Agentic_seL4_AFP = Agentic_seL4 + description options [timeout = 300] "
    "sessions Bounded_Deducibility_Security theories Agentic_BD_Security"
)
_DESCRIPTION_RE = re.compile(r'(?<=\bdescription)\s+"[^"]*"')
_HEADER_RE = re.compile(r"\btheory\s+(\S+)\s+imports\s+(.*?)\s+begin\b", re.DOTALL)
_DIGEST_RE = re.compile(rf"[0-9a-f]{{64}}  {re.escape(LIBRARY_FILE)}\n")


def import_errors(root: Path) -> list[str]:
    directory = root / "proofs" / "afp"
    if not directory.is_dir():
        return []
    errors = []
    allowed = {"README.md", "ROOT", "reviewed.sha256", f"{THEORY}.thy"}
    for path in sorted(directory.rglob("*")):
        if path.relative_to(directory).as_posix() not in allowed:
            errors.append(f"proofs/afp/{path.relative_to(directory)}: this file is not allowed here")
    missing = sorted(name for name in allowed if not (directory / name).is_file())
    if missing:
        return errors + [f"proofs/afp/{name} is missing" for name in missing]

    session = mask_source((directory / "ROOT").read_text(encoding="utf-8"))[0]
    if " ".join(_DESCRIPTION_RE.sub("", session).split()) != SESSION:
        errors.append("proofs/afp/ROOT differs from the session that proofs/afp_import.py allows")
    source = mask_source((directory / f"{THEORY}.thy").read_text(encoding="utf-8"))[0]
    header = _HEADER_RE.search(source)
    if header is None or header[1] != THEORY or " ".join(header[2].split()) != IMPORTS:
        errors.append(f"proofs/afp/{THEORY}.thy: may import only {IMPORTS}")
    if not _DIGEST_RE.fullmatch((directory / "reviewed.sha256").read_text(encoding="utf-8")):
        errors.append(f"proofs/afp/reviewed.sha256 must hold the digest of {LIBRARY_FILE} and nothing else")
    return errors
