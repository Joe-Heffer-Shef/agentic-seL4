"""Check the sessions that ``proofs/statements.py`` does not cover.

``proofs/afp/`` may use a single theory of one approved AFP entry, and
``proofs/integrity/`` may use seL4's own access-control proofs. It also reads the list of
kernel calls and the description of the agent's image in ``proofs/calls/``, theories of this project.
``proofs/joined/`` may use ``proofs/integrity/`` and ``proofs/refinement/`` together.
``proofs/calls/`` may use AutoCorres2 and ``HOL-Library.Word``. This rejects any other import, any other session and any theory or option that is not on the lists below.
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
    # What each theory imports. A name may include a directory.
    theories: dict[str, str]
    # The whole of ROOT, apart from comments, white space and the description.
    root: str
    other_files: tuple[str, ...] = ()
    # Built on AutoCorres2. proofs/audit.py checks what these theories say separately.
    c_proofs: bool = False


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
            "Agentic_Monitor_Bounds": "Agentic_Monitor_Plan",
            "Agentic_Monitor_At_Work": "Agentic_Monitor_Bounds",
            "Agentic_Start_Up": "Agentic_Monitor_Plan ../calls/Agentic_Agent_Layout",
            "Agentic_From_Boot": "Agentic_Monitor_At_Work Agentic_Start_Up",
            "Agentic_Suspend": "Agentic_Monitor_At_Work",
            "Agentic_Grants": "Agentic_Suspend",
            "Agentic_Domains": "Agentic_Grants",
            "Agentic_Call_Again": "Agentic_Suspend",
            "Agentic_Page_Calls": "Agentic_Grants",
            "Agentic_Memory": "Agentic_Page_Calls",
            "Agentic_Kernel_Shows": "Agentic_Grants Agentic_seL4.Agentic_Kernel_View",
            "Agentic_Domain_Shows": "Agentic_Domains Agentic_Kernel_Shows",
            "Agentic_Memory_Shows": "Agentic_Kernel_Shows Agentic_Memory",
            "Agentic_Programs_Show": "Agentic_Domain_Shows Agentic_Memory_Shows",
            "Agentic_Servers_Show": "Agentic_Programs_Show",
            "Agentic_Kernel_Tells": "Agentic_Servers_Show",
            "Agentic_Program_Learns": "Agentic_Kernel_Tells",
            "Agentic_Programs_Alike": "Agentic_Program_Learns",
            "Agentic_Same_Answers": "Agentic_Programs_Alike",
        },
        root="session Agentic_seL4_Integrity = Access + description options [timeout = 1800] "
        "sessions Agentic_seL4 directories ../calls theories Agentic_Integrity Agentic_Monitor_Calls "
        "Agentic_Monitor_Plan Agentic_Monitor_Bounds Agentic_Monitor_At_Work Agentic_Start_Up Agentic_From_Boot "
        "Agentic_Suspend Agentic_Grants Agentic_Domains Agentic_Call_Again Agentic_Page_Calls Agentic_Memory "
        "Agentic_Kernel_Shows Agentic_Domain_Shows Agentic_Memory_Shows Agentic_Programs_Show Agentic_Servers_Show "
        "Agentic_Kernel_Tells Agentic_Program_Learns Agentic_Programs_Alike Agentic_Same_Answers",
    ),
    "joined": Session(
        theories={
            "Agentic_Both_Sides": "Agentic_seL4_Integrity.Agentic_Program_Learns Agentic_seL4_Refinement.Agentic_C_Covers",
            "proof/Agentic_Set_Aside": "Agentic_seL4.Agentic_Kernel_View",
            "proof/Agentic_Joined": "Agentic_Set_Aside Agentic_seL4_Both_Sides.Agentic_Both_Sides",
            "proof/Agentic_Joined_Covers": "Agentic_Joined",
            "proof/Agentic_Joined_Example": "Agentic_Joined_Covers",
            "proof/Agentic_Joined_Learning": "Agentic_Joined_Example",
            "proof/Agentic_Joined_Pairs": "Agentic_Joined_Learning",
            "proof/Agentic_Joined_Runs": "Agentic_Joined_Pairs Agentic_seL4_Integrity.Agentic_Same_Answers",
            "proof/Agentic_Whole_Runs": "Agentic_Joined_Runs",
            "proof/Agentic_Whole_Runs_Example": "Agentic_Whole_Runs",
        },
        root="session Agentic_seL4_Both_Sides = Agentic_seL4_Integrity + description options [timeout = 7200] "
        "sessions Simpl AutoCorres2 AutoCorres2_Main Agentic_seL4_C_Core Agentic_seL4_C_Base Agentic_seL4_Refinement "
        "theories Agentic_Both_Sides session Agentic_seL4_Joined in proof = Agentic_seL4_Both_Sides + description "
        "options [timeout = 1200] theories Agentic_Set_Aside Agentic_Joined Agentic_Joined_Covers Agentic_Joined_Example "
        "Agentic_Joined_Learning Agentic_Joined_Pairs Agentic_Joined_Runs Agentic_Whole_Runs Agentic_Whole_Runs_Example",
        other_files=("prepare.py",),
    ),
    "calls": Session(
        theories={
            "Agentic_Kernel_Calls": "HOL-Library.Word",
            "Agentic_Layout": "Agentic_Kernel_Calls",
            "Agentic_Agent_Layout": "Agentic_Layout",
            "Agentic_Platform_C": "Agentic_Kernel_Calls AutoCorres2_Main.AutoCorres_Main",
            "Agentic_Serve_C": "Agentic_Kernel_Calls AutoCorres2_Main.AutoCorres_Main",
            "Agentic_Start_C": "Agentic_Kernel_Calls AutoCorres2_Main.AutoCorres_Main",
            "Agentic_Library_C": "Agentic_Kernel_Calls AutoCorres2_Main.AutoCorres_Main",
            "Agentic_Tool_Contracts": "HOL-Library.Word",
            "Agentic_Tool_Memory": "AutoCorres2_Main.AutoCorres_Main",
            "Agentic_Dispatch_C": "Agentic_Tool_Contracts AutoCorres2_Main.AutoCorres_Main",
            "Agentic_Sanitiser_C": "AutoCorres2_Main.AutoCorres_Main",
            "Agentic_Credentials_C": "AutoCorres2_Main.AutoCorres_Main",
            "Agentic_Remote_C": "AutoCorres2_Main.AutoCorres_Main",
            "Agentic_Code_Exec_C": "AutoCorres2_Main.AutoCorres_Main",
            "Agentic_File_Store_C": "AutoCorres2_Main.AutoCorres_Main",
            "proof/Agentic_Platform_Calls": "Agentic_seL4_Platform_C.Agentic_Platform_C",
            "proof/Agentic_Serve_Calls": "Agentic_seL4_Platform_C.Agentic_Serve_C",
            "proof/Agentic_Start_Calls": "Agentic_seL4_Platform_C.Agentic_Start_C",
            "proof/Agentic_Library_Calls": "Agentic_seL4_Platform_C.Agentic_Library_C",
            "proof/Agentic_Clean_Up": "Agentic_seL4_Platform_C.Agentic_Dispatch_C "
            "Agentic_seL4_Platform_C.Agentic_Tool_Memory",
            "proof/Agentic_Requests": "Agentic_Clean_Up",
            "proof/Agentic_Server_Turns": "Agentic_Requests",
            "proof/Agentic_Sanitiser": "Agentic_seL4_Platform_C.Agentic_Sanitiser_C "
            "Agentic_seL4_Platform_C.Agentic_Tool_Contracts Agentic_seL4_Platform_C.Agentic_Tool_Memory",
            "proof/Agentic_Credentials": "Agentic_seL4_Platform_C.Agentic_Credentials_C "
            "Agentic_seL4_Platform_C.Agentic_Tool_Contracts Agentic_seL4_Platform_C.Agentic_Tool_Memory",
            "proof/Agentic_Remote": "Agentic_seL4_Platform_C.Agentic_Remote_C Agentic_seL4_Platform_C.Agentic_Tool_Memory",
            "proof/Agentic_Held_Code": "Agentic_seL4_Platform_C.Agentic_Code_Exec_C "
            "Agentic_seL4_Platform_C.Agentic_Tool_Memory",
            "proof/Agentic_File_Store": "Agentic_seL4_Platform_C.Agentic_File_Store_C",
            "proof/Agentic_Call_Checks": "Agentic_seL4_Platform_C.Agentic_Agent_Layout "
            "Agentic_Platform_Calls Agentic_Serve_Calls Agentic_Start_Calls Agentic_Library_Calls "
            "Agentic_Clean_Up Agentic_Sanitiser Agentic_Credentials Agentic_Server_Turns Agentic_Remote "
            "Agentic_Held_Code Agentic_File_Store",
        },
        root="session Agentic_seL4_Platform_C = AutoCorres2_Main + description options [timeout = 1200] "
        "theories Agentic_Agent_Layout Agentic_Platform_C Agentic_Serve_C Agentic_Start_C Agentic_Library_C "
        "Agentic_Tool_Contracts Agentic_Tool_Memory Agentic_Dispatch_C Agentic_Sanitiser_C Agentic_Credentials_C "
        "Agentic_Remote_C Agentic_Code_Exec_C Agentic_File_Store_C "
        "session Agentic_seL4_Kernel_Calls in proof = Agentic_seL4_Platform_C + description "
        "options [timeout = 1200] theories Agentic_Platform_Calls Agentic_Serve_Calls Agentic_Start_Calls "
        "Agentic_Library_Calls Agentic_Clean_Up Agentic_Requests Agentic_Server_Turns Agentic_Sanitiser "
        "Agentic_Credentials Agentic_Remote Agentic_Held_Code Agentic_File_Store Agentic_Call_Checks",
        other_files=(
            "any_tool.c",
            "c-include/sel4utils/util.h",
            "c-include/stddef.h",
            "c-include/stdio.h",
            "c-include/stdlib.h",
            "c-include/utils/util.h",
            "code_exec.c",
            "credential_store.c",
            "file_store.c",
            "libsel4/libsel4.c",
            "networked_tool.c",
            "sanitiser.c",
        ),
        c_proofs=True,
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
    parents = {parent.as_posix() for file in allowed for parent in Path(file).parents}
    errors = [
        f"{name}/{path.relative_to(directory)}: this file is not allowed here"
        for path in sorted(directory.rglob("*"))
        if path.relative_to(directory).as_posix() not in (parents if path.is_dir() else allowed)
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
        if header is None or header[1] != Path(theory).name or imports != expected:
            errors.append(f"{name}/{theory}.thy: may import only {expected}")
    if "reviewed.sha256" in session.other_files:
        if not _DIGEST_RE.fullmatch(
            (directory / "reviewed.sha256").read_text(encoding="utf-8")
        ):
            errors.append(
                f"{name}/reviewed.sha256 must hold the digest of {LIBRARY_FILE} and nothing else"
            )
    return errors
