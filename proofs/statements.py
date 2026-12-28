#!/usr/bin/env python3
"""Snapshots of what each proved theorem says.

Isabelle checks proofs, not meaning. Weakening a statement, or a definition it
uses, can leave every proof passing. For each proved theorem in
``project/plan.toml``, this writes ``proofs/statements/<id>.txt`` with the
statement, its witness and every project definition they depend on.
``proofs/audit.py`` fails when a snapshot is out of date, so a change of meaning
always appears in a diff that a person can review.

Definitions are found by reading the theory sources, so that this runs without
Isabelle. Two things guard against leaving one out. Source text that is not
understood is an error. ``--confirm`` compares the result with the dependencies
that ``Agentic_Checks.thy`` and ``Agentic_C_Checks.thy`` take from Isabelle;
``scripts/isabelle.sh build`` and ``scripts/isabelle.sh refinement`` run it.

Usage: statements.py [--check | --confirm LOG [--session NAME]]
"""

from __future__ import annotations

import argparse
import re
import sys
import tomllib
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "proofs"))

from ml_guard import C_THEORY  # noqa: E402
from prover.extraction import (  # noqa: E402
    _AND_RE,
    _COMMANDS,
    _CONST_KINDS,
    _CONTEXT_ELEMENTS,
    _ELEMENT_RE,
    _LEMMA_KINDS,
    _LOCALE_KINDS,
    _PROOF_RE,
    C_COMMANDS,
    Command,
    declared_name,
    extract_premises,
    mask_source,
    scan_commands,
)
from prover.library import _HEADER_RE, _IMPORT_RE, Session, parse_root  # noqa: E402

SESSION = "Agentic_seL4"
# HOL and Pure bring in no command that the audit does not know about.
_LIBRARY_SESSIONS = frozenset({"HOL", "Pure"})
# The sessions for the C code, in build order, and what each may extend.
C_SESSIONS = {
    "Agentic_seL4_C_Core": frozenset({"AutoCorres2_Main"}),
    "Agentic_seL4_C_Base": frozenset({"Agentic_seL4_C_Core"}),
    "Agentic_seL4_Refinement": frozenset({"Agentic_seL4_C_Base"}),
}
# Each session that ends by checking statements, and its theory that does so.
CHECK_THEORIES = {SESSION: "Agentic_Checks", "Agentic_seL4_Refinement": "Agentic_C_Checks"}
_SYMBOL_RE = re.compile(r"\\<\^?\w+>")
_WORD_RE = re.compile(r"[A-Za-z][\w']*(?:\.[A-Za-z][\w']*)*")
_COMMENT_RE = re.compile(r"\\<comment>\s*\\<open>.*?\\<close>", re.DOTALL)
# Commands that change what other text means without naming a constant that a
# statement mentions. They are always included.
_AMBIENT = frozenset(
    {*C_COMMANDS, "ML", "ML_file", "adhoc_overloading", "axiomatization", "consts", "declaration",
     "global_interpretation", "hide_const", "hide_type", "interpretation", "local_setup", "no_adhoc_overloading", "no_notation", "no_syntax",
     "no_translations", "no_type_notation", "nonterminal", "notation", "parse_ast_translation", "parse_translation",
     "setup", "subclass", "sublocale", "syntax", "syntax_declaration", "translations", "type_notation", "typedecl",
     "unbundle"}
)  # fmt: skip
# Blocks whose contents are ambient. An overloaded operator is used by its
# library name, so nothing in a statement shows which definition applies.
_AMBIENT_BLOCKS = frozenset({"bundle", "instantiation", "overloading"})
# Commands that define something in a way that is not followed here.
_NOT_FOLLOWED = frozenset(
    {"bnf", "coinductive_set", "copy_bnf", "corec", "corecursive", "free_constructors", "lift_bnf",
     "lift_definition", "primcorec", "primcorecursive", "quotient_definition", "quotient_type", "specification"}
)  # fmt: skip
# Other words that may start a line of a theory.
_LINE_WORDS = _CONTEXT_ELEMENTS | frozenset(
    "also and apply assume back by case consider define defer done finally fix from have hence interpret is let "
    "monos moreover morphisms next nitpick note obtain oops prefer presume private proof qed qualified quickcheck "
    "show sledgehammer sorry subgoal supply then thus ultimately unfolding using with".split()
)
# Names that Isabelle derives from a declared one, such as case_t and f_update.
_DERIVED_PREFIXES = ("case_", "rec_", "corec_", "map_", "set_", "rel_", "pred_", "size_", "Abs_", "Rep_", "is_", "un_")
_DERIVED_SUFFIXES = ("_update", "_rel", "_graph", "_dom", "_sumC", "_ext", "_scheme", "_axioms", "p")
# In these, the declared name still has its earlier meaning on the right-hand side.
_NOT_RECURSIVE = frozenset({"type_synonym", "record", "typedef", *_LOCALE_KINDS})
# ROOT options under which a build can pass without checking every proof.
_UNSAFE_OPTION_RE = re.compile(r"\b(quick_and_dirty|skip_proofs|condition)\b")
_TIMEOUT_RE = re.compile(r"\[\s*timeout\s*=\s*\d+\s*\]")
# Other library theories can add commands and proof methods that run ML. For example,
# HOL-ex.Cartouche_Examples has the method ml_tactic.
_LIBRARY_THEORIES = frozenset({"Main", "Complex_Main", "Pure"})
# The sessions for the C code may also import these. proofs/ml_guard.py knows the commands that they add.
_C_LIBRARY_THEORIES = frozenset({"AutoCorres2_Main.AutoCorres_Main", "Word_Lib.More_Word"})
_IMPLICATION_RE = re.compile(r"\\<(?:Long|long)rightarrow>|\\<Rrightarrow>|==>|-->|⟹|⟶")
_PROP_RE = re.compile(
    r'(?P<string>"[^"]*")|(?P<label>[A-Za-z][\w\']*\s*(?:\[[^\]]*\]\s*)?:(?!:))|(?P<word>[A-Za-z][\w\'.]*)|(?P<pattern>\(\s*is\b)'
)


class StatementError(ValueError):
    """A statement is written in a way that the audit does not accept."""


@dataclass(frozen=True)
class Declaration:
    name: str
    kind: str
    theory: str
    text: str
    locale: str
    order: tuple[int, int]  # position of the theory in the build, then in the theory
    lines: tuple[int, int] = (0, 0)
    ambient: bool = False
    hides: bool = False  # hides an earlier declaration of the same name
    constants: frozenset[str] = field(default=frozenset(), compare=False)
    types: frozenset[str] = field(default=frozenset(), compare=False)
    # The fixed parts of each notation. Text that uses it contains all of them.
    notation: tuple[frozenset[str], ...] = field(default=(), compare=False)


class Theories:
    """The declarations of the theories that the project's sessions build.

    ``directory`` has ``Agentic_seL4``. ``refinement``, if given, has the sessions for the C code.
    """

    def __init__(self, directory: Path, refinement: Path | None = None) -> None:
        self.errors: list[str] = []
        self.built: list[str] = []
        self.declarations: list[Declaration] = []
        self._proofs = directory.resolve().parent
        self._paths: dict[str, Path] = {}
        self._sessions: dict[str, str] = {}  # the session of each theory
        self._scope: dict[str, set[str]] = {}  # each theory with all that it imports
        self._loaded: dict[str, Session] = {}
        self._tops: dict[str, Path] = {}  # the directory that each session must stay in
        self._load_sessions(directory, {SESSION: _LIBRARY_SESSIONS})
        if refinement is not None:
            self._load_sessions(refinement, C_SESSIONS)
        for i, theory in enumerate(self.built):
            self._read(i, theory, self.source(theory))
        self._definitions = [d for d in self.declarations if d.kind not in _LEMMA_KINDS]
        self._hiding = {d.theory for d in self._definitions if d.kind.startswith("hide_")}

    def check_theory(self, theory: str) -> str:
        """The theory that must check a theorem of ``theory``."""
        return CHECK_THEORIES[SESSION if self._sessions[theory] == SESSION else "Agentic_seL4_Refinement"]

    def source(self, theory: str) -> str:
        return self._paths[theory].read_text(encoding="utf-8")

    def _load_sessions(self, directory: Path, allowed: dict[str, frozenset[str]]) -> None:
        """Load the theories of the sessions in ``allowed``, each with the sessions that it may extend."""
        root = directory / "ROOT"
        where = f"proofs/{directory.name}/ROOT"
        if not root.is_file():
            self.errors.append(f"{where} is missing")
            return
        clean, mask = mask_source(root.read_text(encoding="utf-8"))
        for option in sorted(set(_UNSAFE_OPTION_RE.findall(clean))):
            self.errors.append(f"{where} must not set {option!r}")
        # An option name may be quoted, with characters written as codes, so allow only what is used.
        if (
            not clean.isascii()
            or re.search(r"\\\d{3}", clean)
            or not all(_TIMEOUT_RE.fullmatch(o) for o in re.findall(r"\[[^\]]*\]?", mask))
        ):
            self.errors.append(f"{where} may set only the option 'timeout'")
        found = {s.name: s for s in reversed(parse_root(root, ""))}
        for name, parents in allowed.items():
            session = found.get(name)
            if session is None:
                self.errors.append(f"{where} does not define session {name}")
                return
            if name == SESSION and session.directory.resolve() != directory.resolve():
                self.errors.append(f"{where} builds {name} from another directory, {session.directory.name!r}")
                return
            if not session.directory.resolve().is_relative_to(directory.resolve()):
                self.errors.append(f"{where} builds {name} from outside proofs/{directory.name}")
                return
            if session.parent not in parents:
                self.errors.append(f"{where}: {name} must extend {' or '.join(sorted(parents))}, not {session.parent!r}")
            self._loaded[name], self._tops[name] = session, directory.resolve()
            for theory in session.roots:
                self._visit(theory, root, where, name)

    def _visit(self, name: str, importer: Path, where: str, session: str) -> str:
        """Load a theory and return its base name, or "" for a library theory."""
        resolved = self._resolve(name, importer, where, session)
        if resolved is None:
            return ""
        path, session = resolved
        theory = path.stem
        if theory in self._paths:
            if self._paths[theory] != path:
                self.errors.append(f"{where}: two theories are called {theory}")
            return theory
        self._paths[theory] = path
        self._sessions[theory] = session
        header = _HEADER_RE.search(mask_source(path.read_text(encoding="utf-8"))[0])
        if header is None:
            self.errors.append(f"{self._shown(path)}: cannot read the theory header")
        elif not header.group().endswith("begin"):
            self.errors.append(f"{self._shown(path)}: declares its own keywords, which the audit does not understand")
        self._scope[theory] = {theory}
        for quoted, bare in _IMPORT_RE.findall(header.group("imports")) if header else ():
            imported = self._visit(quoted or bare, path, self._shown(path), session)
            self._scope[theory] |= self._scope.get(imported, set())
        self.built.append(theory)
        return theory

    def _shown(self, path: Path) -> str:
        return f"proofs/{path.relative_to(self._proofs)}"

    def _resolve(self, name: str, importer: Path, where: str, session: str) -> tuple[Path, str] | None:
        """The file and session of an imported theory, or None if Isabelle's library has it."""
        qualifier, _, base = name.rpartition(".") if "/" not in name else ("", "", name)
        if session != SESSION and name in _C_LIBRARY_THEORIES:
            return None
        if qualifier and (qualifier not in self._loaded or (session == SESSION and qualifier != SESSION)):
            self.errors.append(
                f"{where}: imports {name!r}. Only project theories, Main and Complex_Main are allowed, because "
                "another library theory could add a command that runs ML"
            )
            return None
        source = self._loaded[qualifier or session]
        directories = [source.directory, *source.directories]
        # A qualified name is looked up in its own session, and any other name beside the importing file first.
        beside = [] if qualifier and qualifier != session else [importer.parent]
        places = beside if "/" in name else [*beside, *directories]
        found = {p for d in places if (p := (d / f"{base}.thy").resolve()).is_file()}
        if base in _LIBRARY_THEORIES and not qualifier:
            if found:
                self.errors.append(f"{where}: {base} is both a project file and a library theory")
            return None
        if len(found) != 1:
            self.errors.append(f"{where}: {'several files match' if found else 'cannot find'} the import {name!r}")
            return None
        path = found.pop()
        top = self._tops[source.name]
        if not path.is_relative_to(top):
            self.errors.append(f"{where}: imports {name!r} from outside {self._shown(top)}")
            return None
        return path, source.name

    def _read(self, index: int, theory: str, raw: str) -> None:
        where = self._shown(self._paths[theory])
        self._reject_unknown_commands(where, raw)
        for command in scan_commands(raw):
            seg, kind = command.segment, command.kind
            line = seg.clean.count("\n", 0, seg.start) + 1
            if kind in _NOT_FOLLOWED:
                self.errors.append(f"{where}:{line}: the audit does not understand {kind!r}")
                continue
            ambient = (
                kind in _AMBIENT
                or (kind == "declare" and "[[" in seg.mask[seg.start : seg.end])
                or kind in _AMBIENT_BLOCKS
                or (kind in _CONST_KINDS and bool(_AMBIENT_BLOCKS & set(command.blocks)))
            )
            defines = kind in _CONST_KINDS or kind in _LOCALE_KINDS
            if not (ambient or defines):
                continue
            if not kind.startswith(("ML", "setup", "local_setup")):
                seg.cut(_PROOF_RE)
            last = seg.start + len(seg.clean[seg.start : seg.end].rstrip())
            lines = (line, line + seg.clean.count("\n", seg.start, last))
            decl = _describe(command, theory, (index, seg.start), lines, ambient)
            if defines and not (decl.constants or decl.types):
                self.errors.append(f"{where}:{line}: cannot tell what this {kind} declares")
            if any(not parts for parts in decl.notation):
                self.errors.append(f"{where}:{line}: this notation has no symbol to search for")
            if not _without_comments(decl.text).isascii():
                self.errors.append(f"{where}:{line}: write symbols as \\<name>, not as Unicode characters")
            self.declarations.append(decl)
        self.declarations += [
            Declaration(p.name, p.kind, theory, p.statement, p.locale, (index, _offset(raw, p.line)))
            for p in extract_premises(theory, raw, theory)
            if p.kind in _LEMMA_KINDS
        ]

    def _reject_unknown_commands(self, where: str, raw: str) -> None:
        """Report a line that starts with a word which is not an Isabelle command known here."""
        _, mask = mask_source(raw)
        header = _HEADER_RE.search(mask)
        start = header.end() if header else 0
        for m in re.finditer(r"^(?:init-autocorres|[A-Za-z_][\w']*)", mask[start:], re.MULTILINE):
            if m.group() not in _COMMANDS and m.group() not in _LINE_WORDS:
                line = mask.count("\n", 0, start + m.start()) + 1
                self.errors.append(f"{where}:{line}: the audit does not understand {m.group()!r}")

    def lemma(self, theory: str, name: str) -> Declaration | None:
        return next(
            (d for d in self.declarations if (d.theory, d.name) == (theory, name) and d.kind in _LEMMA_KINDS), None
        )

    def ambient_for(self, theory: str) -> list[Declaration]:
        """The commands that can change the meaning of any text in ``theory``."""
        return [d for d in self._definitions if d.ambient and d.theory in self._scope[theory]]

    def definitions_for(self, *users: Declaration) -> list[Declaration]:
        """Every project definition that ``users`` depend on, directly or not.

        Matching is by name and notation, so a variable that shares a
        constant's name adds a definition that is not needed.
        """
        found: set[Declaration] = set()
        queue = list(users)
        while queue:
            for decl in self._used_by(queue.pop()):
                if decl not in found:
                    found.add(decl)
                    queue.append(decl)
        return sorted(found, key=lambda d: d.order)

    def _visible(self, decl: Declaration, user: Declaration) -> bool:
        if decl.theory == user.theory:
            return decl.order < user.order or (decl.order == user.order and user.kind not in _NOT_RECURSIVE)
        return decl.theory in self._scope[user.theory]

    def _used_by(self, user: Declaration) -> set[Declaration]:
        text = _without_comments(user.text)
        plain = _SYMBOL_RE.sub(" ", text)
        short: set[str] = set()
        qualified: set[str] = set()
        for name in _WORD_RE.findall(plain):
            parts = name.split(".")
            for part in parts:
                (qualified if len(parts) > 1 else short).update(_origins(part))
        visible = [d for d in self._definitions if self._visible(d, user)]
        used: set[Declaration] = set()
        for names_of in (lambda d: d.constants, lambda d: d.types):
            candidates: dict[str, list[Declaration]] = {}
            for decl in visible:
                for name in names_of(decl):
                    if name in qualified or ("\\" in name and name in text):
                        used.add(decl)
                    if name in short:
                        candidates.setdefault(name, []).append(decl)
            for decls in candidates.values():
                used |= self._latest(decls, user)
        used |= {d for d in visible if any(all(part in text for part in parts) for parts in d.notation)}
        return used

    def _latest(self, decls: list[Declaration], user: Declaration) -> set[Declaration]:
        """Those that a short name can refer to, as a later declaration hides an earlier one."""
        if self._hiding & self._scope[user.theory]:
            return set(decls)
        return {d for d in decls if not any(other.hides and other != d and self._visible(d, other) for other in decls)}


def _offset(raw: str, line: int) -> int:
    return sum(len(text) + 1 for text in raw.split("\n")[: line - 1])


def _without_comments(text: str) -> str:
    return _COMMENT_RE.sub(" ", text)


def _origins(word: str) -> set[str]:
    """``word`` and the names that Isabelle could have derived it from."""
    names = {word}
    for prefix in _DERIVED_PREFIXES:
        names |= {n.removeprefix(prefix) for n in names}
    for suffix in _DERIVED_SUFFIXES:
        names |= {n.removesuffix(suffix) for n in names}
    return names - {""}


def _describe(
    command: Command, theory: str, order: tuple[int, int], lines: tuple[int, int], ambient: bool
) -> Declaration:
    seg, kind = command.segment, command.kind
    mask = seg.mask[: seg.end]
    constants: set[str] = set()
    types: set[str] = set()
    names: list[str] = []
    if kind in _LOCALE_KINDS:
        names = [seg._name_at(seg.pos)[0]]
    elif kind in _CONST_KINDS:
        # In "fun f ... and g ... where", each name follows an outer "and".
        if kind in ("datatype", "codatatype"):
            header = seg.end
        else:
            stop = re.compile(r"(?<![\w'.])(?:where|for)(?![\w'.])").search(mask, seg.pos)
            header = stop.start() if stop else seg.end
        starts = [seg.pos, *(m.end() for m in _AND_RE.finditer(mask, seg.pos, header))]
        names = [declared_name(seg, start) for start in starts]
    names = [n for n in names if n]
    if kind in ("record", "type_synonym", "typedef", "datatype", "codatatype"):
        types.update(names)
    else:
        constants.update(names)
    if kind == "class":
        types.update(names)
    constants.update(_members(kind, mask[seg.pos :]))
    return Declaration(
        name=names[0] if names else kind,
        kind=kind,
        theory=theory,
        text=seg.text,
        locale=seg.locale or command.locale,
        order=order,
        lines=lines,
        ambient=ambient,
        hides=not (command.locale or command.modifiers or ambient),
        constants=frozenset(constants),
        types=frozenset(types),
        notation=() if ambient else tuple(_notation(seg.clean[seg.pos : seg.end], mask[seg.pos :])),
    )


def _members(kind: str, mask: str) -> list[str]:
    """Fields and constructors, which are used without naming their type."""
    if kind in ("record", "class"):
        return re.findall(r"([A-Za-z][\w']*)\s*::", mask)
    if kind == "typedef" and (m := re.search(r"\bmorphisms\s+([\w']+)\s+([\w']+)", mask)):
        return list(m.groups())
    if kind in ("datatype", "codatatype"):
        # Constructors follow "=" or "|". Selectors, as in (hd: 'a), come before ":".
        return re.findall(r"[=|]\s*(?:[A-Za-z][\w']*\s*:\s*)?([A-Za-z][\w']*)", mask) + re.findall(
            r"([A-Za-z][\w']*)\s*:(?!:)", mask
        )
    return []


def _notation(clean: str, mask: str) -> list[frozenset[str]]:
    """The fixed parts of each mixfix annotation, such as (infix "\\<approx>" 50)."""
    found = []
    for m in re.finditer(r'\(\s*(?:(?:infix[lr]?|binder)\s*)?("[^"]*")', mask):
        template = _unquote(clean[m.start(1) : m.end(1)])
        # A cartouche inside the template describes layout. A quote makes the next character literal.
        while (outer := re.sub(r"\\<open>(?:(?!\\<open>).)*?\\<close>|\\<index>", " ", template)) != template:
            template = outer
        parts = re.sub(r"'(\S)|' |\((?:\d+)?|[_)/]|\s", lambda q: q.group(1) or " ", template).split()
        found.append(frozenset(parts))
    return found


def _unquote(text: str) -> str:
    for opener, closer in (("\\<open>", "\\<close>"), ("‹", "›"), ('"', '"')):
        if text.startswith(opener):
            return text[len(opener) : -len(closer)]
    return text


def _tidy(prop: str) -> str:
    return " ".join(prop.split())


def parse_statement(statement: str) -> tuple[list[str], list[str]]:
    """The hypotheses and conclusions of a lemma.

    Anything other than ``fixes``, ``assumes`` and ``shows`` is an error, so that
    no hypothesis is skipped.
    """
    clean, mask = mask_source(statement)
    label = re.compile(r'\s*\w+\s*(?:"[^"]*"|[\w\'.]+)?\s*(?:\[[^\]]*\]\s*)?:(?!:)').match(mask)
    elements = [(m.group(), m.start(), m.end()) for m in _ELEMENT_RE.finditer(mask)]
    start = label.end() if label else 0
    if not elements:
        elements = [("shows", start, start)]
    elif mask[start : elements[0][1]].strip():
        raise StatementError(f"cannot read {_tidy(clean[start : elements[0][1]])!r}")
    found: dict[str, list[str]] = {"assumes": [], "shows": []}
    for (element, _, begin), end in zip(elements, [*(e[1] for e in elements[1:]), len(clean)]):
        if element in found:
            found[element] += _propositions(clean, mask, begin, end)
        elif element != "fixes":
            raise StatementError(f"{element!r} is not accepted here. Use only fixes, assumes and shows")
    for conclusion in found["shows"]:
        if _IMPLICATION_RE.search(conclusion):
            raise StatementError("write every hypothesis under 'assumes', not with an implication in the conclusion")
    if not found["shows"]:
        raise StatementError("no conclusion found")
    return found["assumes"], found["shows"]


def _propositions(clean: str, mask: str, pos: int, end: int) -> list[str]:
    props = []
    while pos < end:
        if mask[pos].isspace():
            pos += 1
            continue
        m = _PROP_RE.match(mask, pos, end)
        if m is None:
            raise StatementError(f"cannot read {_tidy(clean[pos:end])!r}")
        pos = m.end()
        if m.lastgroup == "string":
            props.append(_tidy(_unquote(clean[m.start() : m.end()])))
        elif m.lastgroup == "word" and m.group() in ("if", "when"):
            raise StatementError(f"write every hypothesis under 'assumes', not with {m.group()!r}")
        elif m.lastgroup == "word" and m.group() != "and":
            if m.group() in _CONTEXT_ELEMENTS:
                raise StatementError(f"{m.group()!r} is not accepted here")
            props.append(m.group())  # a proposition may be a single unquoted word
        elif m.lastgroup == "pattern":
            depth = 1
            while pos < end and depth:
                depth += (mask[pos] == "(") - (mask[pos] == ")")
                pos += 1
    return props


def without(hypotheses: list[str], conclusions: list[str], i: int) -> str:
    """The theorem without hypothesis ``i``, as one proposition with its variables free."""

    def operand(prop: str) -> str:
        outer = prop
        while (inner := re.sub(r"\([^()]*\)", "", outer)) != outer:
            outer = inner
        return prop if re.fullmatch(r"[\w'.\s]*", outer) else f"({prop})"

    conclusion = " \\<and> ".join(map(operand, conclusions) if len(conclusions) > 1 else conclusions)
    rest = [operand(h) for j, h in enumerate(hypotheses) if j != i]
    if not rest:
        return conclusion
    return " \\<and> ".join(rest) + " \\<longrightarrow> " + operand(conclusion)


def denied(lemma: Declaration) -> str | None:
    """P, for a lemma that says "\\<not> (\\<forall>x y. P)" and nothing else."""
    clean, mask = mask_source(lemma.text)
    prop = re.fullmatch(r'\s*\w+\s+[\w\']+\s*:\s*("[^"]*")\s*', mask)
    text = _tidy(_unquote(clean[prop.start(1) : prop.end(1)])) if prop else ""
    m = re.fullmatch(r"\\<not> ?\((.*)\)", text)
    if not m:
        return None
    inner = m.group(1)
    # Reject \<not> (P) \<and> (Q), where the opening and closing parentheses do not pair.
    depth = 0
    for ch in inner:
        depth += (ch == "(") - (ch == ")")
        if depth < 0:
            return None
    if depth != 0:
        return None
    body = re.fullmatch(r"(?:\\<forall>(?:\s*(?:[\w']+|\([\w' ]+::[^.)]+\)))+\. ?)?(.*)", inner)
    return body.group(1) if body else None


def _parts(theories: Theories, thm: dict) -> tuple[list[Declaration], list[Declaration], list[Declaration]] | None:
    """The statements, definitions and ambient commands that a snapshot shows."""
    names = [thm["name"], *([thm["witness"]] if thm.get("witness") else [])]
    lemmas = [theories.lemma(thm["theory"], n) for n in names]
    if None in lemmas:
        return None
    ambient = theories.ambient_for(thm["theory"])
    definitions = [d for d in theories.definitions_for(*lemmas, *ambient) if not d.ambient]
    return lemmas, definitions, ambient


def render(theories: Theories, thm: dict) -> str | None:
    """The snapshot for one register entry, or None if a declaration is missing."""
    found = _parts(theories, thm)
    if found is None:
        return None
    lemmas, definitions, ambient = found
    parts = [
        f"{thm['id']} {thm['name']}\n\n"
        "Generated by proofs/statements.py (make statements). A change here is a change to\n"
        "what the theorem means: review it against docs/spec/ before accepting it.",
        "== Theorem ==",
        lemmas[0].text,
    ]
    if len(lemmas) > 1:
        parts += ["== Witness ==", lemmas[1].text]
    parts.append("== Definitions ==")
    parts += [f"[{d.theory}]\n{d.text}" for d in definitions]
    if ambient:
        parts += ["== Notation and other global commands ==", *(f"[{d.theory}]\n{d.text}" for d in ambient)]
    return "\n\n".join("\n".join(line.rstrip() for line in p.splitlines()) for p in parts) + "\n"


_DEPENDENCY_RE = re.compile(r"^statement-check: (\S+) (\S+) (\d+) (const|type) (\S+)$", re.MULTILINE)


def confirm(plan: dict, theories: Theories, log: str, session: str = SESSION) -> list[str]:
    """Constants and types that Isabelle says a theorem depends on, but its snapshot does not show.

    ``log`` is from building ``session``, which covers only the theorems that its check theory checks.
    """
    reported: dict[str, list[tuple[str, int, str, str]]] = {}
    for tid, theory, line, kind, name in _DEPENDENCY_RE.findall(log):
        reported.setdefault(tid, []).append((theory, int(line), kind, name))
    problems = []
    for thm in plan.get("theorem", []):
        if thm.get("status") != "proved":
            continue
        if thm["theory"] in theories.built and theories.check_theory(thm["theory"]) != CHECK_THEORIES[session]:
            continue
        tid = thm["id"]
        found = _parts(theories, thm)
        if tid not in reported or found is None:
            problems.append(f"{tid}: Isabelle reported no dependencies")
            continue
        shown = [(d.theory, *d.lines) for d in (*found[1], *found[2])]
        reads_c = any(d.theory == C_THEORY and d.kind == "install_C_file" for d in found[2])
        for theory, line, kind, name in reported[tid]:
            # AutoCorres2 gives some constants that it makes from C code a line in its own source files.
            if theory == C_THEORY and reads_c and line > theories.source(theory).count("\n"):
                continue
            if not any(theory == t and first <= line <= last for t, first, last in shown):
                problems.append(f"{tid}: proofs/statements/ leaves out {kind} {name} ({theory}.thy:{line})")
    return problems


def expected(plan: dict, theories: Theories) -> dict[str, str]:
    """File name and contents of every snapshot that should exist."""
    out = {}
    for thm in plan.get("theorem", []):
        if thm.get("status") == "proved" and (text := render(theories, thm)) is not None:
            out[f"{thm['id'].lower()}.txt"] = text
    return out


def stale(plan: dict, theories: Theories, root: Path) -> list[str]:
    directory = root / "proofs" / "statements"
    want = expected(plan, theories)
    have = {p.name: p.read_text(encoding="utf-8") for p in directory.glob("*.txt")}
    return sorted(n for n in want.keys() | have.keys() if want.get(n) != have.get(n))


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true", help="report out-of-date snapshots without writing them")
    ap.add_argument("--confirm", type=Path, metavar="LOG", help="compare with the dependencies in an Isabelle build log")
    ap.add_argument("--session", choices=CHECK_THEORIES, default=SESSION, help="the session that the log is from")
    args = ap.parse_args(argv)
    plan = tomllib.loads((ROOT / "project" / "plan.toml").read_text(encoding="utf-8"))
    theories = Theories(ROOT / "proofs" / "theories", ROOT / "proofs" / "refinement")
    if args.confirm:
        log = args.confirm.read_text(encoding="utf-8", errors="replace")
        problems = theories.errors + confirm(plan, theories, log, args.session)
        for problem in problems:
            print(f"error: {problem}", file=sys.stderr)
        if not problems:
            print("statements: every definition that Isabelle reports is in proofs/statements/")
        return 1 if problems else 0
    changed = stale(plan, theories, ROOT)
    if args.check:
        for name in changed:
            print(f"error: proofs/statements/{name} is out of date", file=sys.stderr)
        return 1 if changed else 0
    want = expected(plan, theories)
    directory = ROOT / "proofs" / "statements"
    directory.mkdir(exist_ok=True)
    for name in changed:
        if name in want:
            (directory / name).write_text(want[name], encoding="utf-8")
        else:
            (directory / name).unlink()
        print(f"updated proofs/statements/{name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
