"""Make a copy of AutoCorres2 that can be loaded beside l4v.

Usage: python3 proofs/joined/prepare.py AFP_THYS TARGET

Isabelle names a constant after its theory, without the session. Two theories with the same name
can therefore not meet in one session. AutoCorres2 brings a few that l4v has too, so they get a
new name here. ``Word_Lib`` is left out: both sides use the one in l4v. No statement
changes. One line of ML and one proof do. If one of those edits no longer fits, this stops.
"""

from __future__ import annotations

import re
import shutil
import sys
from pathlib import Path

ENTRIES = ("AutoCorres2", "Simpl")
# The theories that l4v also has, in lib/.
CLASHES = (
    "Distinct_Prop",
    "Less_Monad_Syntax",
    "TermPatternAntiquote",
    "WordSetup",
    "Word_Lemmas_Internal",
    "Word_Lemmas_32_Internal",
    "Word_Lemmas_64_Internal",
)
PREFIX = "AC2_"
SUMO = "Word_Lib_Sumo"
# Each file, after renaming, and the text to replace in it.
EDITS = (
    # l4v calls the architecture AARCH64, and AutoCorres2 calls it ARM64. One session has one name.
    (
        "AutoCorres2/c-parser/Target_Architecture.thy",
        '(try (getenv_strict) "L4V_ARCH" |>',
        '(try (getenv_strict) "L4V_ARCH" |> Option.map (fn "AARCH64" => ARM64_N | n => n) |>',
    ),
    # l4v gives the simplifier more rules, so its first step already ends this proof.
    (
        f"AutoCorres2/lib/{PREFIX}Word_Lemmas_32_Internal.thy",
        "    apply (simp add: word_le_nat_alt sz power_add len2 field_simps bintrunc_Suc_numeral)\n"
        "    using le_trans take_bit_nat_less_eq_self by blast\n",
        "    by (simp add: word_le_nat_alt sz power_add len2 field_simps bintrunc_Suc_numeral)\n",
    ),
)


def rename(text: str) -> str:
    text = re.sub(rf"(?<![\w.])({'|'.join(CLASHES)})(?!\w)", rf"{PREFIX}\1", text)
    # l4v's version of this theory also loads l4v's own lemmas, which AutoCorres2 does not expect.
    return re.sub(rf"\bWord_Lib\.{SUMO}\b", PREFIX + SUMO, text)


def prepare(afp: Path, target: Path) -> None:
    for entry in ENTRIES:
        shutil.copytree(afp / entry, target / entry)
    (target / "ROOTS").write_text("\n".join(ENTRIES) + "\n", encoding="utf-8")

    for path in sorted((target / "AutoCorres2").rglob("*")):
        if path.suffix == ".thy" or path.name == "ROOT":
            old = path.read_text(encoding="utf-8")
            new = rename(old)
            if new != old:
                path.write_text(new, encoding="utf-8")
            if path.stem in CLASHES:
                path.rename(path.with_name(f"{PREFIX}{path.name}"))

    sumo = (afp / "Word_Lib" / f"{SUMO}.thy").read_text(encoding="utf-8")
    head, body = sumo.split("begin", 1)
    names, count = re.subn(r"(?m)^( +)(\w+)$", r"\1Word_Lib.\2", head)
    if not count or f"theory {SUMO}" not in names:
        raise SystemExit(f"unexpected header in {SUMO}.thy")
    names = names.replace(f"theory {SUMO}", f"theory {PREFIX}{SUMO}")
    (target / "AutoCorres2/lib" / f"{PREFIX}{SUMO}.thy").write_text(
        names + "begin" + body, encoding="utf-8"
    )

    for name, old, new in EDITS:
        path = target / name
        text = path.read_text(encoding="utf-8")
        if text.count(old) != 1:
            raise SystemExit(f"unexpected text in {name}")
        path.write_text(text.replace(old, new), encoding="utf-8")


if __name__ == "__main__":
    prepare(Path(sys.argv[1]), Path(sys.argv[2]))
