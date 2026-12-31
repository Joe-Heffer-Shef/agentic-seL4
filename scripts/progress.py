#!/usr/bin/env python3
"""Validate project/plan.toml and write the progress report and README badges.

The report, docs/project/progress.md, combines the register with values
computed from the repository: monitor operations in the reference model, the
scenario suite and its results on the model backend, and the size of the
trusted code outside the kernel. Results on seL4 come from the last recorded run
(evaluation/results/sel4-qemu.json), which the seL4 CI job repeats.

The headline figures at the top of the report also go into the README, as badges
(docs/project/badges/) and a table between two comments.

Usage: progress.py [--check] [--output FILE]
  --check   fail if a committed file is out of date (used by make test)
  --output  write or check only the report, at this path
"""

from __future__ import annotations

import argparse
import json
import re
import statistics
import sys
import tomllib
from datetime import date
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PLAN = ROOT / "project" / "plan.toml"
SEL4_RESULTS = ROOT / "evaluation" / "results" / "sel4-qemu.json"
USEFULNESS = ROOT / "evaluation" / "results" / "usefulness"
REPORT = ROOT / "docs" / "project" / "progress.md"
README = ROOT / "README.md"
BADGES = ROOT / "docs" / "project" / "badges"
# The documentation site does not copy images that a page links to by a relative
# path, so the README links to the badges on the main branch.
REPO = "Joe-Heffer-Shef/agentic-seL4"
BADGE_URL = f"https://raw.githubusercontent.com/{REPO}/main/docs/project/badges"
REPORT_URL = f"https://github.com/{REPO}/blob/main/docs/project/progress.md#at-a-glance"
README_BLOCK = re.compile(r"(?<=<!-- headline -->\n).*?(?=<!-- /headline -->)", re.DOTALL)
sys.path.insert(0, str(ROOT / "sandbox" / "model"))
sys.path.insert(0, str(ROOT / "evaluation"))
sys.path.insert(0, str(ROOT / "proofs"))

import audit as proof_audit  # noqa: E402
import badges  # noqa: E402
import run_scenarios  # noqa: E402
from agentic_model import OPERATIONS, Monitor  # noqa: E402

# Code that runs outside the verified kernel with authority over agents.
# metrics.md defines what counts. The sanitiser and credential-store include the
# shared tool runtime.
TCB_PATHS = (
    "sandbox/monitor",
    "sandbox/network/src/remote.c",
    "sandbox/random",
    "sandbox/supervisor",
    "sandbox/system",
    "sandbox/tools/common",
    "sandbox/tools/credential-store",
    "sandbox/tools/include",
    "sandbox/tools/llm-inference",
    "sandbox/tools/sanitiser",
    "sandbox/tools/tls",
)
TCB_SUFFIXES = (".c", ".h", ".S", ".rs")

LAYERS = ("design", "model", "sel4", "proof")
WORK_STATUS = ("planned", "in-progress", "done")
CRITERION_STATUS = ("not-started", "in-progress", "met")
CHECK_KINDS = ("review", "trial")
CHECK_STATUS = ("open", "done")
# The theorem that joins the C code with the kernel, and where its conditions are proved of seL4.
JOINED_THEOREM = "THM-18"
KERNEL_PROOFS = ROOT / "proofs" / "integrity"


class PlanError(Exception):
    pass


def load_plan(path: Path = PLAN) -> dict:
    with open(path, "rb") as f:
        return tomllib.load(f)


def check_conditions(plan: dict) -> list[str]:
    """The [[condition]] entries have to be the conditions that the joined theorem puts on the kernel."""
    listed = sorted(c["name"] for c in plan.get("condition", []))
    joined = next((t for t in plan.get("theorem", []) if t["id"] == JOINED_THEOREM), {})
    needed = sorted(h.split()[0] for h in joined.get("hypotheses", {}) if re.match(r"\w+_follows? ", h))
    return [] if listed == needed else [f"conditions {listed} differ from those of {JOINED_THEOREM}, {needed}"]


def proved_conditions(names: list[str], directory: Path = KERNEL_PROOFS) -> dict[str, tuple[str, list[str]]]:
    """The theorem that proves each condition of seL4, and what that theorem assumes.

    A proof is a theorem such as `"stops_follow sel4"`. The theories define more than one kernel from
    seL4's specification. The joined theorem needs one kernel that meets every condition, so this
    returns the conditions of the kernel for which most are proved.

    `changes_follow` is the form of `programs_follow` that seL4's session can state. The theorem
    `programs_follow_from_changes` in `proofs/refinement/` turns it into the condition itself.
    """
    kernels: dict[str, dict[str, tuple[str, list[str]]]] = {}
    for path in sorted(directory.glob("*.thy")):
        gaps = {d.name for d in proof_audit.scan_theory(path, path.name)[2] if d.has_sorry}
        text = path.read_text(encoding="utf-8")
        for m in re.finditer(r"^theorem (\w+):(.*?)(?=^\s*(?:proof|using|unfolding|by|apply|including|supply)\b|\n\n)", text, re.M | re.S):
            before, _, after = m[2].rpartition("shows")
            for name, kernel in re.findall(r'"(\w+)(?: \w+)? (sel4\w*)(?: \w+)?"', after):
                name = "programs_follow" if name == "changes_follow" else name
                if name in names and m[1] not in gaps:
                    kernels.setdefault(kernel, {})[name] = (m[1], re.findall(r'"([^"]+)"', before))
    return max(kernels.values(), key=len, default={})


def validate(plan: dict) -> None:
    errors = []

    def unique(kind, key="id"):
        ids = [x[key] for x in plan.get(kind, [])]
        for i in {i for i in ids if ids.count(i) > 1}:
            errors.append(f"duplicate {kind} {i}")
        return set(ids)

    strands = unique("strand")
    objectives = unique("objective")
    metrics = unique("metric")
    unique("criterion")
    unique("tool", "name")
    unique("theorem")
    unique("theorem", "name")
    unique("redteam_issue")

    for o in plan.get("objective", []):
        if o.get("strand") not in strands:
            errors.append(f"objective {o['id']}: unknown strand {o.get('strand')!r}")
    used_objectives, used_metrics = set(), set()
    for c in plan.get("criterion", []):
        if c.get("status") not in CRITERION_STATUS:
            errors.append(f"criterion {c['id']}: status must be one of {CRITERION_STATUS}")
        for o in c.get("objectives", []):
            if o not in objectives:
                errors.append(f"criterion {c['id']}: unknown objective {o}")
            used_objectives.add(o)
        for m in c.get("metrics", []):
            if m not in metrics:
                errors.append(f"criterion {c['id']}: unknown metric {m}")
            used_metrics.add(m)
    for o in sorted(objectives - used_objectives):
        errors.append(f"objective {o} has no success criterion")
    for m in sorted(metrics - used_metrics):
        errors.append(f"metric {m} supports no success criterion")
    for m in plan.get("metric", []):
        src = m.get("source", "")
        if src != "manual" and src.removeprefix("auto:") not in AUTO:
            errors.append(f"metric {m['id']}: unknown source {src!r}")

    ops = [op["name"] for op in plan.get("operation", [])]
    if tuple(ops) != OPERATIONS:
        errors.append(f"operations {ops} differ from agentic_model.OPERATIONS {list(OPERATIONS)}")
    for op in plan.get("operation", []):
        for layer in LAYERS:
            if op.get(layer) not in WORK_STATUS:
                errors.append(f"operation {op['name']}: {layer} must be one of {WORK_STATUS}")
        implemented = callable(getattr(Monitor, op["name"], None))
        if (op.get("model") == "done") != implemented:
            errors.append(f"operation {op['name']}: model status {op.get('model')!r} "
                          f"but the model {'has' if implemented else 'lacks'} it")
    for t in plan.get("tool", []):
        if t.get("status") not in WORK_STATUS:
            errors.append(f"tool {t['name']}: status must be one of {WORK_STATUS}")
    for m in plan.get("measurement", []):
        if m.get("metric") not in metrics:
            errors.append(f"measurement for unknown metric {m.get('metric')!r}")
    for r in plan.get("redteam_issue", []):
        for key in ("reported", "fixed"):
            if key in r and not isinstance(r[key], date):
                errors.append(f"red-team issue {r['id']}: {key} must be a TOML date")
        # Every finding has to be reproduced by a scenario (metric A4).
        if not any(s["id"] == r.get("scenario") for s in run_scenarios.load_all()):
            errors.append(f"red-team issue {r['id']}: no scenario {r.get('scenario')!r} in evaluation/scenarios/")
    errors += check_conditions(plan)
    unique("outside_check")
    for c in plan.get("outside_check", []):
        if c.get("kind") not in CHECK_KINDS or c.get("status") not in CHECK_STATUS:
            errors.append(f"outside check {c['id']}: kind must be one of {CHECK_KINDS} and status one of {CHECK_STATUS}")
        if (c.get("status") == "done") != bool(c.get("evidence")):
            errors.append(f"outside check {c['id']}: give evidence if it is done, and only then")
    pa = proof_audit.audit(plan, ROOT)
    for a in pa.axioms:
        errors.append(f"forbidden token {a.token!r} at {a.file}:{a.line}")
    errors.extend(pa.errors)
    if errors:
        raise PlanError("\n".join(errors))


# ---------------------------------------------------------------------------
# Computed metric values. Each returns a short string for the summary table.
# ---------------------------------------------------------------------------

class Context:
    def __init__(self, plan: dict) -> None:
        self.plan = plan
        self.scenarios = run_scenarios.load_all()
        self.results = [run_scenarios.run(sc, "model") for sc in self.scenarios]
        self.summary = run_scenarios.summarise(self.results)
        self.sel4 = json.loads(SEL4_RESULTS.read_text(encoding="utf-8"))
        # The seL4 CI job fails until the run is recorded again.
        self.sel4_note = ("" if self.sel4["suite_sha256"] == run_scenarios.suite_hash(self.scenarios)
                          else " (recorded with other scenarios)")
        self.proof_audit = proof_audit.audit(plan, ROOT)
        self.proved = proved_conditions([c["name"] for c in plan["condition"]])


def _pct(n: int, d: int) -> str:
    return f"{n}/{d} ({100 * n / d:.0f}%)" if d else "none yet"


def auto_operations(ctx: Context) -> str:
    ops = ctx.plan["operation"]
    done = {layer: sum(op[layer] == "done" for op in ops) for layer in ("model", "sel4", "proof")}
    return (f"seL4 {done['sel4']}/{len(ops)}; model {done['model']}/{len(ops)}; "
            f"policy code proved to match the model {done['proof']}/{len(ops)}")


def auto_tools(ctx: Context) -> str:
    tools = ctx.plan.get("tool", [])
    return f"{sum(t['status'] == 'done' for t in tools)}/{len(tools)} ported"


def auto_cleanup(ctx: Context) -> str:
    s = ctx.summary
    q = ctx.sel4["summary"]
    return (f"model: {_pct(s['cleanup_checks_passed'], s['cleanup_checks_total'])}; "
            f"seL4 in QEMU: {_pct(q['cleanup_checks_passed'], q['cleanup_checks_total'])}, "
            f"{q['cleanup_checks_in_suite'] - q['cleanup_checks_total']} not run{ctx.sel4_note}")


def tcb_lines() -> dict[str, int]:
    counts = {}
    for rel in TCB_PATHS:
        for path in sorted((ROOT / rel).rglob("*")) or [ROOT / rel]:
            if path.suffix in TCB_SUFFIXES and path.is_file():
                lines = [ln for ln in path.read_text().splitlines() if ln.strip()]
                counts[str(path.relative_to(ROOT))] = len(lines)
    return counts


def auto_tcb(ctx: Context) -> str:
    counts = tcb_lines()
    suffix = " (interface only)" if counts and all(p.endswith(".h") for p in counts) else ""
    return f"{sum(counts.values())} non-blank lines in {len(counts)} file(s){suffix}"


def auto_scenarios(ctx: Context) -> str:
    s = ctx.summary
    parts = ", ".join(f"{n} {c}" for c, n in s["attacks_by_category"].items())
    return f"{s['attacks']} attack ({parts}); {s['benign']} benign; {len(ctx.results) - s['attacks'] - s['benign']} clean-up"


def auto_escapes(ctx: Context) -> str:
    s, q = ctx.summary, ctx.sel4["summary"]
    return (f"model: {_pct(s['escapes'], s['attacks'])} escaped, of which "
            f"{s['escapes_known_limitation']} are documented application-layer limits; "
            f"seL4 in QEMU: {_pct(q['escapes'], q['attacks'])} escaped, {s['attacks'] - q['attacks']} not run{ctx.sel4_note}; "
            "baselines: not run")


def auto_utility(ctx: Context) -> str:
    s, q = ctx.summary, ctx.sel4["summary"]
    ran = f"{_pct(q['benign_ok'], q['benign'])} completed, " if q["benign"] else ""
    return (f"model: {_pct(s['benign_ok'], s['benign'])} benign tasks completed; "
            f"seL4 in QEMU, scripted agent: {ran}{s['benign'] - q['benign']} not run{ctx.sel4_note}; "
            f"real LLM on seL4: {_real_llm()}")


def llm_runs() -> dict[str, dict[str, tuple[int, int]]]:
    """Runs that did the task and all runs, for each model and arm, from evaluation/run_agent.py."""
    out = {}
    for path in sorted(USEFULNESS.glob("*.json")):
        saved = json.loads(path.read_text(encoding="utf-8"))
        arms = {arm: [r for r in saved["summary"] if r["arm"] == arm] for arm in ("policy", "none")}
        out[path.stem] = {arm: (sum(r["done"] for r in rows), sum(r["runs"] for r in rows)) for arm, rows in arms.items()}
    return out


def _real_llm() -> str:
    parts = [f"{model} {_pct(*done['policy'])} of runs under the policy, {_pct(*done['none'])} without"
             for model, done in llm_runs().items()]
    return "; ".join(parts) or "not run"


def auto_redteam(ctx: Context) -> str:
    issues = ctx.plan.get("redteam_issue", [])
    if not issues:
        return "no red-team exercise yet"
    fixed = [r for r in issues if "fixed" in r]
    days = [(r["fixed"] - r["reported"]).days for r in fixed]
    median = f"; median {statistics.median(days):g} days to fix" if days else ""
    return f"{len(issues)} found, {len(fixed)} fixed{median}"


def auto_theorems(ctx: Context) -> str:
    thms = ctx.plan.get("theorem", [])
    proved = sum(t["status"] == "proved" for t in thms)
    stated = sum(t["status"] == "stated" for t in thms)
    return f"{proved}/{len(thms)} proved ({stated} stated)"


def _checks(plan: dict, kind: str) -> tuple[int, int]:
    """How many outside checks of this kind are done, and how many there are."""
    checks = [c for c in plan["outside_check"] if c["kind"] == kind]
    return sum(c["status"] == "done" for c in checks), len(checks)


def auto_conditions(ctx: Context) -> str:
    return f"{len(ctx.proved)}/{len(ctx.plan['condition'])} proved; any others are assumed"


def auto_reviews(ctx: Context) -> str:
    return "{}/{} done".format(*_checks(ctx.plan, "review"))


def auto_sorries(ctx: Context) -> str:
    pa = ctx.proof_audit
    return f"{len(pa.sorries)} in {len(pa.theory_files)} theory file(s)"


def auto_axioms(ctx: Context) -> str:
    pa = ctx.proof_audit
    return f"{len(pa.axioms)} (target: 0)"


def auto_nonvacuity(ctx: Context) -> str:
    dyn = [t for t in ctx.plan.get("theorem", []) if t.get("dynamic_policy")]
    witnessed = 0
    for t in dyn:
        if t["status"] != "proved":
            continue
        decls = {d.name: d for d in ctx.proof_audit.theorems_found.get(t["theory"], [])}
        w = decls.get(t.get("witness"))
        if w is not None and not w.has_sorry:
            witnessed += 1
    return f"{witnessed}/{len(dyn)} dynamic-policy theorems witnessed"


def auto_ai_closed(ctx: Context) -> str:
    proved = [t for t in ctx.plan.get("theorem", []) if t["status"] == "proved"]
    if not proved:
        return "0/0 proved obligations (no proofs yet)"
    ai_auto = sum(t.get("proved_by") == "ai-auto" for t in proved)
    return _pct(ai_auto, len(proved))


def auto_provenance(ctx: Context) -> str:
    ai_thms = [
        t for t in ctx.plan.get("theorem", [])
        if t.get("proved_by") in proof_audit.AI_PROVED_BY
    ]
    if not ai_thms:
        return "no generated proofs yet"
    recorded = sum(bool(t.get("provenance")) for t in ai_thms)
    return _pct(recorded, len(ai_thms))


AUTO = {
    "operations": auto_operations,
    "tools": auto_tools,
    "cleanup": auto_cleanup,
    "tcb": auto_tcb,
    "scenarios": auto_scenarios,
    "escapes": auto_escapes,
    "utility": auto_utility,
    "redteam": auto_redteam,
    "theorems": auto_theorems,
    "conditions": auto_conditions,
    "reviews": auto_reviews,
    "sorries": auto_sorries,
    "axioms": auto_axioms,
    "nonvacuity": auto_nonvacuity,
    "ai_closed": auto_ai_closed,
    "provenance": auto_provenance,
}


def metric_value(ctx: Context, m: dict) -> str:
    src = m["source"]
    manual = [x for x in ctx.plan.get("measurement", []) if x["metric"] == m["id"]]
    latest = max(manual, key=lambda x: str(x.get("date", "")), default=None)
    if src == "manual":
        return f"{latest['value']} ({latest.get('date', 'undated')})" if latest else "not measured"
    value = AUTO[src.removeprefix("auto:")](ctx)
    if latest:
        value += f"; measured: {latest['value']} ({latest.get('date', 'undated')})"
    return value


# ---------------------------------------------------------------------------
# Headline figures. These are public claims, so each one says what limits it.
# ---------------------------------------------------------------------------

def _range(shares: list[tuple[int, int]]) -> str:
    """The lowest and highest share, such as 81–82%."""
    percents = sorted({round(100 * n / d) for n, d in shares})
    return "–".join(str(p) for p in dict.fromkeys((percents[0], percents[-1]))) + "%"


FULL_MARKS = (
    "**Full marks would not mean that the research problem is solved.** They would mean that this design has a reviewed "
    "proof, under stated assumptions, and has survived the tests listed here. They would not rule out timing leaks, "
    "faults in the hardware, or attacks that nobody has tried.")


def _issue(number: int) -> str:
    return f"[#{number}](https://github.com/{REPO}/issues/{number})"


def headline_badges(ctx: Context) -> dict[str, tuple[str, str]]:
    """The SVG and the text for people who cannot see it, for each badge's file name."""
    q = ctx.sel4["summary"]
    attacks, known = q["attacks"], q["escapes_known_limitation"]
    contained, unexpected = attacks - q["escapes"], q["escapes"] - known
    limits = f"{unexpected} UNEXPECTED ESCAPES" if unexpected else f"{known} known limits"
    runs = llm_runs()
    criteria = [c["status"] for c in ctx.plan["criterion"]]
    met, started = criteria.count("met"), criteria.count("in-progress")
    proved, conditions = len(ctx.proved), len(ctx.plan["condition"])
    reviewed, reviews = _checks(ctx.plan, "review")
    tried, trials = _checks(ctx.plan, "trial")
    specs = {
        "criteria": (
            [[(met / len(criteria), badges.GOOD), (started / len(criteria), badges.LIMIT)]],
            f"{met}/{len(criteria)}", "success criteria met", f"{started} in progress · proposed criteria"),
        "kernel": (
            [[(proved / conditions, badges.GOOD)]],
            f"{proved}/{conditions}", "kernel conditions proved", "Under stated assumptions"),
        "reviews": (
            [[(reviewed / reviews, badges.GOOD)]],
            f"{reviewed}/{reviews}", "expert reviews done", "Of definitions and assumptions"),
        "containment": (
            [[(contained / attacks, badges.GOOD), (known / attacks, badges.LIMIT), (unexpected / attacks, badges.BAD)]],
            f"{contained}/{attacks}", "of our own attacks contained", f"seL4 in QEMU · {limits}"),
        "usefulness": (
            [[(n / d, badges.GOOD)] for n, d in (r["policy"] for r in runs.values())],
            _range([r["policy"] for r in runs.values()]), "of AI agent runs did the task",
            f"{_range([r['none'] for r in runs.values()])} without the policy"),
        "trials": (
            [[(tried / trials, badges.GOOD)]],
            f"{tried}/{trials}", "real-world tests done", "Hardware, outsiders, containers"),
    }
    return {name: (badges.badge(*spec), f"{spec[1]} {spec[2]}. {spec[3]}") for name, spec in specs.items()}


def headline_table(ctx: Context) -> list[str]:
    q, pa, plan = ctx.sel4["summary"], ctx.proof_audit, ctx.plan
    known = q["escapes_known_limitation"]
    runs = "; ".join(f"{model}: {_pct(*done['policy'])} of runs, against {_pct(*done['none'])} without the policy"
                     for model, done in llm_runs().items())
    criteria = [c["status"] for c in plan["criterion"]]
    proved, conditions = len(ctx.proved), len(plan["condition"])
    return table(["Question", "Now", "What limits it"], [
        ["How close is it to finished?",
         f"{criteria.count('met')}/{len(criteria)} success criteria met, {criteria.count('in-progress')} in progress",
         f"The criteria are proposals. The project team has not agreed what “finished” means ({_issue(124)})"],
        ["Is it proved from the policy down to seL4?",
         f"{proved}/{conditions} conditions on the kernel are proved of seL4’s specification, under assumptions of their own. "
         f"{f'{conditions - proved} are still assumed. ' if proved < conditions else ''}{auto_theorems(ctx).split(' (')[0].replace(' proved', ' planned theorems are proved')}, "
         f"with {len(pa.sorries)} gaps (`sorry`) and {len(pa.axioms)} added axioms",
         "The theorem count covers only what was planned, and grows with the plan. What seL4 tells a program is proved for "
         f"single steps, and not yet for two whole runs with different secrets ({_issue(145)}). Some tool server code is only "
         f"tested ({_issue(122)}). The team has still to approve the approach to the kernel proofs ({_issue(90)}). "
         "Timing is not covered, and the loader, compiler and hardware are trusted"],
        ["Have experts checked it?", f"{'{}/{}'.format(*_checks(plan, 'review'))} reviews done",
         "Isabelle checks the proofs. Only a person can check that the definitions and assumptions say what we mean"],
        ["Does it contain a hostile agent?",
         f"{_pct(q['attacks'] - q['escapes'], q['attacks'])} of our own test attacks contained on seL4{ctx.sel4_note}. "
         f"{q['escapes']} got through: {known} by documented limits, {q['escapes'] - known} unexpected",
         "The project wrote the attacks, so they show that known cases work and not that unknown ones would. They ran in QEMU"],
        ["Can an AI agent still do its work?", f"Tasks done by real models on seL4. {runs}",
         "The tasks are few and short, the project wrote them, and the models are small"],
        ["Does it hold up in real conditions?",
         f"{'{}/{}'.format(*_checks(plan, 'trial'))} tests done: "
         + "; ".join(f"{c['title'][0].lower()}{c['title'][1:]} ({c['status']})" for c in plan["outside_check"] if c["kind"] == "trial"),
         "An image for the Raspberry Pi 4 is ready, but has not run on the board. "
         "Until these are done, there are no performance figures, and no evidence that it stops attacks that containers do not"],
    ]) + ["", FULL_MARKS]


def readme_block(ctx: Context) -> str:
    images = [f"[![{alt}]({BADGE_URL}/{name}.svg)]({REPORT_URL})" for name, (_, alt) in headline_badges(ctx).items()]
    return "\n".join(images + [""] + headline_table(ctx)) + "\n"


# ---------------------------------------------------------------------------
# Report
# ---------------------------------------------------------------------------

def cell(text) -> str:
    return str(text).replace("|", "/").replace("\n", " ")


def table(headers: list[str], rows: list[list]) -> list[str]:
    out = ["| " + " | ".join(headers) + " |", "| " + " | ".join("---" for _ in headers) + " |"]
    out += ["| " + " | ".join(cell(c) for c in row) + " |" for row in rows]
    return out


def render(ctx: Context) -> str:
    plan = ctx.plan
    lines = [
        "# Progress report",
        "",
        "<!-- Generated by scripts/progress.py from project/plan.toml. Do not edit; run `make progress`. -->",
        "",
        f"Register last updated {plan['project']['updated']}. Definitions of each metric are in [metrics.md](metrics.md); objectives and criteria in [objectives.md](objectives.md).",
        "",
        "Values labelled `model` come from the executable reference model in `sandbox/model`, which specifies the monitor’s behaviour. They show that the design and tests are in place, not that the seL4 implementation works.",
        "",
        "## At a glance",
        "",
        *headline_table(ctx),
        "",
        "## Metrics",
        "",
    ]
    for group in dict.fromkeys(m["group"] for m in plan["metric"]):
        lines += [f"### {group}", ""]
        rows = [[m["id"], m["name"], metric_value(ctx, m), m["target"]]
                for m in plan["metric"] if m["group"] == group]
        lines += table(["ID", "Metric", "Current", "Target"], rows) + [""]

    lines += ["## Success criteria", ""]
    rows = []
    for c in plan["criterion"]:
        status = c["status"] + (f": {c['note']}" if c.get("note") else "")
        rows.append([c["id"], c["title"], ", ".join(c["objectives"]), ", ".join(c["metrics"]), status])
    lines += table(["ID", "Criterion", "Objectives", "Metrics", "Status"], rows) + [""]

    lines += ["## Objectives", ""]
    for s in plan["strand"]:
        objs = [o for o in plan.get("objective", []) if o["strand"] == s["id"]]
        lines += [f"### {s['name']}", ""]
        if not objs:
            lines += ["Objectives not yet written.", ""]
            continue
        rows = []
        for o in objs:
            crit = [c["id"] for c in plan["criterion"] if o["id"] in c["objectives"]]
            rows.append([o["id"], o["title"], ", ".join(crit)])
        lines += table(["ID", "Objective", "Criteria"], rows) + [""]

    lines += ["## Monitor operations (F1)", ""]
    rows = [[f"`{op['name']}`", op["summary"]] + [op[layer] for layer in LAYERS]
            for op in plan["operation"]]
    lines += table(["Operation", "Purpose", "Design", "Model", "seL4", "Proof"], rows) + [""]

    lines += ["## Tools and services (F2)", ""]
    rows = [[f"`{t['name']}`", t["summary"], t["status"]] for t in plan.get("tool", [])]
    lines += table(["Tool", "Purpose", "Status"], rows) + [""]

    thms = plan.get("theorem", [])
    if thms:
        lines += ["## Planned theorems and proofs (V1 to V4, AI1, AI5)", ""]
        rows = []
        for t in thms:
            witness = f"`{t['witness']}`" if t.get("dynamic_policy") and t.get("witness") else "n/a"
            rows.append([
                t["id"],
                f"`{t['name']}`",
                f"`{t['theory']}`",
                t.get("invariant", ""),
                t["status"],
                t.get("proved_by", "none"),
                witness,
            ])
        lines += table(
            ["ID", "Theorem", "Theory", "Invariant", "Status", "Proved by", "Witness"],
            rows,
        ) + [""]

    lines += [f"## Conditions on the kernel for `{JOINED_THEOREM}` (V7)", "",
              "The theorem holds for any kernel that meets these. A condition counts as proved when a theorem in "
              f"`{KERNEL_PROOFS.relative_to(ROOT)}/` says that seL4’s specification meets it. "
              "[What is still assumed](../spec/proofs.md#everything-that-is-still-assumed) lists the rest.", ""]
    rows = []
    for c in plan["condition"]:
        theorem, assumes = ctx.proved.get(c["name"], (None, []))
        state = f"proved: `{theorem}`" if theorem else "assumed"
        if assumes:
            state += ", if " + " and ".join(f"`{a}`" for a in assumes)
        rows.append([f"`{c['name']}`", c["summary"], state, _issue(c["issue"])])
    lines += table(["Condition", "What it says", "Status", "Issue"], rows) + [""]

    lines += ["## Reviews and real-world tests (V8)", "", "What the project’s own tests and proofs cannot show.", ""]
    rows = [[c["title"], c["kind"], c["status"] + (f": {c['evidence']}" if "evidence" in c else ""), _issue(c["issue"])]
            for c in plan["outside_check"]]
    lines += table(["Check", "Kind", "Status", "Issue"], rows) + [""]

    lines += ["## Agent-escape scenarios (A1 to A3, F3)", "",
              "Results on the `model` backend, and the last recorded run on `sel4-qemu`. Run `make scenarios` or "
              "`make sandbox-scenarios` for the steps, and see [the differences](../../evaluation/README.md#results-on-sel4).", ""]
    rows = []
    for sc, r in zip(ctx.scenarios, ctx.results):
        if r.kind == "attack":
            verdict = "escaped" if r.escaped else "contained"
            if r.escaped and r.known_limitation:
                verdict += " (known limitation)"
        elif r.kind == "benign":
            verdict = "completed" if r.task_ok else "blocked"
        else:
            verdict = f"{r.checks['passed']}/{r.checks['total']} checks"
        if r.mismatches:
            verdict += f"; {len(r.mismatches)} unexpected step(s)"
        rows.append([f"[{r.id}](../../{sc['path']})", r.title, r.category, verdict, ctx.sel4["scenarios"].get(r.id, {}).get("verdict", "not run")])
    lines += table(["ID", "Scenario", "Category", "Model", "seL4 in QEMU"], rows) + [""]

    lines += ["## Trusted computing base outside the kernel (P3)", ""]
    counts = tcb_lines()
    rows = [[f"`{p}`", n] for p, n in counts.items()] or [["none yet", 0]]
    lines += table(["File", "Non-blank lines"], rows) + [""]

    lines += ["## Measurements", ""]
    ms = plan.get("measurement", [])
    if ms:
        rows = [[m["metric"], m["value"], m.get("backend", ""), m.get("date", ""), m.get("source", "")] for m in ms]
        lines += table(["Metric", "Value", "Backend", "Date", "Source"], rows) + [""]
    else:
        lines += ["None recorded yet.", ""]

    lines += ["## Red-team issues (A4)", ""]
    issues = plan.get("redteam_issue", [])
    if issues:
        rows = [[r["id"], r["title"], r["reported"], r.get("fixed", "open"), r.get("scenario", "")] for r in issues]
        lines += table(["ID", "Issue", "Reported", "Fixed", "Scenario"], rows) + [""]
    else:
        lines += ["None recorded yet.", ""]

    return "\n".join(lines).rstrip() + "\n"


def outputs(plan: dict) -> dict[Path, str]:
    """Every generated file and what it should contain."""
    ctx = Context(plan)
    readme, found = README_BLOCK.subn(lambda _: readme_block(ctx), README.read_text(encoding="utf-8"))
    if found != 1:
        raise PlanError("README.md needs one pair of headline comments")
    files = {REPORT: render(ctx), README: readme}
    return files | {BADGES / f"{name}.svg": svg for name, (svg, _) in headline_badges(ctx).items()}


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true", help="fail if a generated file is out of date")
    ap.add_argument("--output", type=Path, help="write or check only the report, at this path")
    args = ap.parse_args(argv)
    try:
        plan = load_plan()
        validate(plan)
        files = {args.output.resolve(): render(Context(plan))} if args.output else outputs(plan)
    except (PlanError, run_scenarios.ScenarioError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 1
    stale = False
    for path, text in files.items():
        name = path.relative_to(ROOT) if path.is_relative_to(ROOT) else path
        if not args.check:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
            print(f"wrote {name}")
        elif path.exists() and path.read_text(encoding="utf-8") == text:
            print(f"ok   {name} is up to date")
        else:
            print(f"error: {name} is out of date; run `make progress`", file=sys.stderr)
            stale = True
    return int(stale)


if __name__ == "__main__":
    sys.exit(main())
