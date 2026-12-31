"""Reject ML in theories, apart from known blocks.

ML is the language Isabelle is written in. ML in a theory can switch off proof
checking or replace the function that reports oracles, after which a false
theorem builds. A list of forbidden ML names is easy to get round, so this
allows no ML at all:

* Only commands on ``ALLOWED`` may be used. Every other command of Isabelle's
  ``Main`` is rejected, whether or not it is known to run ML.
* Proof methods that take ML are rejected, and so are document antiquotations
  that are not on ``ALLOWED_ANTIQUOTATIONS``: ``text`` runs the ML inside
  ``@{ML ...}`` and the proof inside ``@{lemma ...}``.
* Text that Isabelle may read differently from this script is rejected.

It also rejects two things that need no ML: ``(unchecked)``, which lets definitions be
circular and so proves ``False`` with no oracle, and the settings of AutoCorres2 that skip a
proof or change what the C code is taken to mean.

The exceptions are the ML of ``Agentic_Checks.thy`` and ``Agentic_C_Checks.thy``, and the
setup that AutoCorres2 needs. Each block must match known text, not only be in the right file.
Claude, the AI agent that wrote much of this project, has reviewed that text. We have no record
of a review by a person (issue 104 asks an Isabelle expert for one).
"""

from __future__ import annotations

import hashlib
import re

from prover.extraction import mask_source

CHECK_THEORIES = frozenset({"Agentic_Checks", "Agentic_C_Checks", "Agentic_Call_Checks"})
# The theory that reads core.c, and all those that may read C code.
C_THEORY = "Agentic_C_Monitor"
C_THEORIES = frozenset({C_THEORY, "Agentic_Platform_C", "Agentic_Serve_C", "Agentic_Start_C", "Agentic_Library_C",
                        "Agentic_Dispatch_C", "Agentic_Sanitiser_C", "Agentic_Credentials_C", "Agentic_Remote_C",
                        "Agentic_Code_Exec_C", "Agentic_File_Store_C"})

# ALLOWED and OTHER_COMMANDS are together every command of Main in this version.
# When it changes, list the commands again, and check each new one before allowing it:
#   isabelle ML_process -l HOL -e 'List.app writeln (Keyword.dest_commands
#     (Thy_Header.get_keywords (Thy_Info.get_theory "Main")))'
ISABELLE_VERSION = "Isabelle2025-2"
ALLOWED = frozenset(
    """
    chapter section subsection subsubsection paragraph subparagraph text txt text_raw
    theory end context locale class bundle open_bundle unbundle experiment notepad
    instantiation instance interpretation global_interpretation sublocale subclass overloading
    lemma theorem corollary proposition schematic_goal lemmas named_theorems declare
    abbreviation axiomatization bnf coinductive coinductive_set codatatype consts copy_bnf
    datatype definition free_constructors fun fun_cases function inductive inductive_cases
    inductive_set inductive_simps lift_bnf lift_definition partial_function primcorec
    primcorecursive primrec quotient_definition quotient_type record setup_lifting
    specification termination type_synonym typedecl typedef
    adhoc_overloading alias default_sort hide_class hide_const hide_fact hide_type
    no_adhoc_overloading no_notation no_syntax no_translations no_type_notation nonterminal
    notation syntax syntax_consts syntax_types translations type_alias type_notation
    also apply apply_end assume back by case consider defer define done finally fix from
    have hence include including interpret let moreover next note obtain oops prefer
    presume proof qed show sorry subgoal supply then thus ultimately unfolding using with write
    export_code find_consts find_theorems nitpick prop quickcheck sledgehammer term thm
    thm_deps thm_oracles try try0 typ unused_thms value
    """.split()
)
OTHER_COMMANDS = frozenset(
    """
    ML ML_command ML_export ML_file ML_file_debug ML_file_no_debug ML_prf ML_val ROOTS_file
    SML_export SML_file SML_file_debug SML_file_no_debug SML_import attribute_setup
    bibtex_file class_deps code_datatype code_deps code_identifier code_monad code_pred
    code_printing code_reflect code_reserved code_thms compile_generated_files
    datatype_compat declaration export_generated_files external_file extract extract_type
    find_unused_assms full_prf functor generate_file help judgment lifting_forget
    lifting_update local_setup locale_deps method_setup nitpick_params nunchaku
    nunchaku_params old_rep_datatype oracle parse_ast_translation parse_translation prf
    print_ML_antiquotations print_abbrevs print_antiquotations print_ast_translation
    print_attributes print_bnfs print_bundles print_case_translations print_cases
    print_claset print_classes print_codeproc print_codesetup print_coercions
    print_commands print_context print_context_tracing print_definitions print_defn_rules
    print_facts print_induct_rules print_inductives print_interps print_locale
    print_locales print_methods print_options print_orders print_quot_maps
    print_quotconsts print_quotients print_quotientsQ3 print_quotmapsQ3 print_record
    print_rules print_simpset print_state print_statement print_syntax print_term_bindings
    print_theorems print_theory print_trans_rules print_translation quickcheck_generator
    quickcheck_params realizability realizers scala_build_generated_files setup
    simproc_setup sledgehammer_params smt_status solve_direct syntax_declaration thy_deps
    typed_print_translation values welcome
    """.split()
)
# The commands that AutoCorres2 and what it uses add to those of Main (found as above, in the
# session Agentic_seL4_C_Base). Those that read C code are allowed only in C_THEORIES, which
# is written for them. Of the others, only "method" is allowed: it combines existing methods.
C_COMMANDS = frozenset(
    "autocorres declare_prototype include_C_file init-autocorres install_C_file new_C_include_dir".split()
)
OTHER_C_COMMANDS = frozenset(
    """
    add_synthesize_pattern array_selectors cond_sorry_modifies_proofs final-autocorres fixed_point
    hoarestate if_architecture_by if_architecture_context install_C_file_expect_reject
    install_C_types lazy_named_theorems mllex mlyacc named_bindings named_rules preferT prefers
    prefersT print_annotated_thm print_synthesize_rules procedures recdef statespace subgoalT
    subgoals subgoalsT synthesize_rules
    """.split()
)
ML_METHODS = frozenset({"tactic", "raw_tactic"})
# Formatting, and antiquotations that print a term, type or fact.
ALLOWED_ANTIQUOTATIONS = frozenset(
    "bold cancel const descr emph enum footnote item prop term text theory_text thm typ verbatim".split()
)

# Isabelle needs no space before a command, so 5ML and simp-ML are both read as ML.
_NAME_RE = re.compile(r"(?:init|final)-autocorres|[A-Za-z][A-Za-z0-9_']*(?:\.[A-Za-z][A-Za-z0-9_']*)*")
# Isabelle ends the variable 'a or ?x at a dot, and reads 'a.ML as 'a, then the proof step ".",
# then ML. In a.ML the dot is part of one name.
_AFTER_VARIABLE_RE = re.compile(r"[?'](?:[\w?']|\\<\^?\w+>)*\.([A-Za-z][\w']*)")
# "overloading c \<equiv> c (unchecked)" turns off the check that definitions are not circular.
_UNCHECKED_RE = re.compile(r"(?<![\w'.])unchecked(?![\w'])")
# Settings of AutoCorres2 that skip a proof, or that take what a C comment or prototype claims as given.
_SETTING_RE = re.compile(r"\b(?:c_parser_assume_\w+|sorry_modifies_proofs|skip_umm_proofs)\b")
_QUOTED_METHOD_RE = re.compile(r'(?:["`]|\\<open>)\s*(?:[\w\']+\.)*(?:raw_)?tactic\s*(?:["`]|\\<close>)')
_ANTIQUOTATION_RE = re.compile(
    r'@\{\s*([A-Za-z][\w.\']*(?=[\s\[\}"`]|\\<open>|$))?|\\<\^(\w+)>\s*(?:\[[^\]]*\]\s*)?\\<open>'
)
_VERBATIM_RE = re.compile(r"\{\*")
_ESCAPE_RE = re.compile(r"\\\d{3}")
_NON_ASCII_RE = re.compile(r"[^\x00-\x7f]")

_FACTS = r"@\{thms(?:\s+[A-Za-z][A-Za-z0-9_']*)+\s*\}"
_FACTS_RE = re.compile(_FACTS)
_ML_BLOCK_RE = re.compile(r'^(ML|setup) ("[^"]*")', re.MULTILINE)
# The two fixed blocks of each check theory, with the names inside @{thms ...} left
# out. A new value here means that the new ML must be reviewed. Claude reviewed these blocks,
# and those of REVIEWED_C_SETUP, on 29 December 2026: docs/spec/proofs.md says what it found.
REVIEWED_ML = {
    "36b5c1fcce3517d389c1cd3f05820229d8673d67026b436658f7ed905de3b04d": "the oracle check",
    "c56e00427d9bafc608f666e5b2971d96f9caff167c9a6f50faeb1b224df17894": "check_statement",
}
# AutoCorres2 needs this after a theory imports two others that extend it.
C_SETUP = "Cached_Theory_Simproc.init_thy"
REVIEWED_C_SETUP = {
    "aa9e1c9a541a60b40001080232dd5ad893fd9f738a9103a93482ae1f37e6ea52": "which C functions change the platform's state",
    "c670efd39b13d97558eed749c75df360f2a3998d71db89c9623b65cac63e767d": "which kernel calls change only the record of calls",
}
# The last block may only call check_statement on named facts.
_CALLS_RE = re.compile(rf'\s*(?:check_statement\s+"[A-Z]+-\d+"(?:\s+(?:{_FACTS}|\[\])){{3}};?\s*)+')


def ml_digest(body: str) -> str:
    return hashlib.sha256(_FACTS_RE.sub("@{thms}", body).encode()).hexdigest()


def _without_reviewed_ml(clean: str, mask: str, theory: str, c_proofs: bool) -> tuple[str, str]:
    """Blank the ML blocks whose text has been reviewed for this theory."""
    for m in _ML_BLOCK_RE.finditer(mask):
        start, end = m.span(2)
        body = clean[start:end]
        if not (body.startswith("\\<open>") and body.endswith("\\<close>")):
            continue
        body = body[len("\\<open>") : -len("\\<close>")]
        if m.group(1) == "ML":
            reviewed = theory in CHECK_THEORIES and (ml_digest(body) in REVIEWED_ML or _CALLS_RE.fullmatch(body))
        else:
            reviewed = c_proofs and (body == C_SETUP or (theory in C_THEORIES and ml_digest(body) in REVIEWED_C_SETUP))
        if reviewed:
            blank = re.sub(r"[^\n]", " ", clean[m.start() : end])
            clean = clean[: m.start()] + blank + clean[end:]
            mask = mask[: m.start()] + blank + mask[end:]
    return clean, mask


def ml_errors(theory: str, raw: str, *, c_proofs: bool = False) -> list[tuple[int, str]]:
    """The line and description of everything in a theory that could run ML.

    ``c_proofs`` is for theories in ``proofs/refinement/`` and ``proofs/calls/``, which build on AutoCorres2.
    """
    clean, mask = mask_source(raw)
    found: list[tuple[int, str]] = []
    # Checked first and everywhere: Isabelle reads the character for \<open> as ordinary
    # text, so using it could make this script take a command for part of a comment.
    for m in _NON_ASCII_RE.finditer(clean):
        found.append((m.start(), f"write symbols as \\<name>, not as the character {m.group()!r}"))
    clean, mask = _without_reviewed_ml(clean, mask, theory, c_proofs)
    rejected = OTHER_COMMANDS
    if c_proofs:
        rejected |= OTHER_C_COMMANDS if theory in C_THEORIES else OTHER_C_COMMANDS | C_COMMANDS
    for m in _NAME_RE.finditer(mask):
        name = m.group()
        if name in rejected:
            why = "is not on the list of commands known not to run ML"
            if name == "ML" and theory in CHECK_THEORIES:
                why = "does not match the reviewed ML in proofs/ml_guard.py"
            found.append((m.start(), f"{name!r} {why}"))
        elif name.rpartition(".")[2] in ML_METHODS:
            found.append((m.start(), f"the proof method {name!r} runs ML"))
    for m in _AFTER_VARIABLE_RE.finditer(mask):
        if m.group(1) in rejected:
            found.append((m.start(1), f"{m.group(1)!r} after a variable and a dot is a command of its own"))
    for m in _UNCHECKED_RE.finditer(mask):
        found.append((m.start(), "'unchecked' allows circular definitions, which prove False"))
    for m in _SETTING_RE.finditer(clean):
        found.append((m.start(), f"the setting {m.group()!r} skips a proof or changes what the C code means"))
    for m in _QUOTED_METHOD_RE.finditer(clean):
        found.append((m.start(), f"the proof method {m.group()} runs ML"))
    for m in _ANTIQUOTATION_RE.finditer(clean):
        if (m.group(1) or m.group(2)) not in ALLOWED_ANTIQUOTATIONS:
            found.append((m.start(), f"the antiquotation {m.group().strip()!r} is not on the list of those known not to run ML"))
    for m in _VERBATIM_RE.finditer(mask):
        found.append((m.start(), "verbatim '{* ... *}' delimiters are not allowed; use \\<open>...\\<close>"))
    for m in _ESCAPE_RE.finditer(clean):
        found.append((m.start(), f"the character code {m.group()!r} could hide a name from the audit"))
    return [(clean.count("\n", 0, pos) + 1, message) for pos, message in sorted(found)]
