"""Host tests of the policy files of the agent image (sandbox/supervisor/policy.py)."""

from __future__ import annotations

import contextlib
import dataclasses
import io
import re
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.append(str(ROOT / "sandbox" / "supervisor"))

import policy  # noqa: E402

AGENT, READ, WRITE, CALL = 9, 1, 2, 4  # task.h and monitor.h
GRANT, MINT, NARROW, REVOKE, TAINT, DECLASSIFY = range(1, 7)


def step(op: str, when: str = "start", holder: str = "agent", **keys) -> str:
    keys = {"when": when, "op": op, "holder": holder, **{k.rstrip("_"): v for k, v in keys.items()}}
    return "[[step]]\n" + "".join(f"{k} = {str(v)}\n" if isinstance(v, (list, int)) else f'{k} = "{v}"\n'
                                  for k, v in keys.items())


def grant(name: str, *rights: str, **keys) -> str:
    return step("grant", object=name, rights=list(rights or ("read", "write")), **keys)


def mint(name: str, buffer: str, **keys) -> str:
    return step("mint", object=name, rights=["call"], buffer=buffer, **keys)


NEEDED = [grant("brief", "read"), grant("workspace", as_="workspace"), grant("model-buffer"),
          mint("model", "model-buffer", as_="model")]


def parse(*steps: str, head: str = 'title = "a test"\n') -> policy.Policy:
    return policy.parse(head + "\n".join([*NEEDED, *steps]))


def rows(p: policy.Policy) -> list[tuple[int, ...]]:
    """The rows for the steps after NEEDED. What follows them in the table has to be empty."""
    table = list(policy.STEP.iter_unpack(p.table()))
    assert not any(any(row) for row in table[len(p.steps):])
    return table[len(NEEDED):len(p.steps)]


class PolicyFiles(unittest.TestCase):
    def test_every_file_can_be_carried_out(self):
        files = sorted(policy.POLICIES.glob("*.toml"))
        self.assertGreater(len(files), 4)
        for path in files:
            self.assertEqual(len(policy.load(path).table()), 8 * policy.STEPS, path.name)

    def test_only_the_comparison_has_no_labels(self):
        without = [p.stem for p in policy.POLICIES.glob("*.toml") if not policy.load(p).labels]
        self.assertEqual(without, ["unconstrained"])

    def test_the_supervisor_uses_the_same_names(self):
        text = (ROOT / "sandbox/supervisor/src/task.c").read_text(encoding="utf-8")
        names = {name: getattr(policy.C, constant)
                 for constant, name in re.findall(r'\[(TASK_\w+)\] = "([a-z-]+)"', text)}
        self.assertEqual(names, policy.OBJECTS)
        self.assertEqual(sorted(names.values()), list(range(policy.C.TASK_KIND_COUNT)))

    def test_the_program_reports_a_bad_file(self):
        with tempfile.TemporaryDirectory() as directory:
            bad = Path(directory) / "bad.toml"
            bad.write_text('title = "empty"\n', encoding="utf-8")
            with contextlib.redirect_stdout(io.StringIO()) as out:
                self.assertEqual(policy.main([str(bad)]), 1)
                self.assertEqual(policy.main([str(policy.POLICIES / "public.toml")]), 0)
        self.assertIn("FAIL bad.toml: ", out.getvalue())


class Tables(unittest.TestCase):
    def test_each_operation_has_its_arguments_in_the_order_of_the_monitor(self):
        c = policy.C
        got = rows(parse(
            grant("sanitiser-buffer", as_="buffer"),
            step("declassify", object="sanitiser", buffer="sanitiser-buffer", as_="out"),
            step("narrow", when="second-prompt", cap="workspace", rights=["read"]),
            step("revoke", when="second-prompt", cap="out"),
            step("taint", when="last-call", labels=["credentials", "personal"])))
        first = len(NEEDED)
        self.assertEqual(got, [
            (1, GRANT, 3, c.TASK_SANITISER_BUFFER, AGENT, c.TASK_SANITISER_BUFFER, READ | WRITE, 0),
            (1, DECLASSIFY, 3, c.TASK_SANITISER, AGENT, c.TASK_SANITISER, 1, 0),
            (3, NARROW, 3, c.TASK_WORKSPACE, AGENT, 1, READ, 0),
            (3, REVOKE, 2, c.TASK_SANITISER, AGENT, first + 1, 0, 0),
            (4, TAINT, 2, 0, AGENT, 3, 0, 0)])

    def test_a_badge_selects_the_named_buffer_and_is_new(self):
        c = policy.C
        got = rows(parse(
            grant("sanitiser-buffer"),
            step("declassify", object="sanitiser", buffer="sanitiser-buffer"),
            step("declassify", object="sanitiser", buffer="sanitiser-buffer"),
            grant("vault", "read", when="plan"),
            grant("sanitiser-vault-buffer", when="plan"),
            step("declassify", when="plan", object="sanitiser", buffer="sanitiser-vault-buffer")))
        badges = [row[6] for row in got if row[1] == DECLASSIFY]
        self.assertEqual(badges, [1, 2, c.AGENTIC_TOOL_BUF_BADGE(1, 0)])


class SeveralTasks(unittest.TestCase):
    """Tasks for one start of the image, one after another."""

    def tables(self, *rules: policy.Policy) -> list[list[tuple[int, ...]]]:
        policy.check_all(rules)
        steps = list(policy.STEP.iter_unpack(policy.tables(rules)))
        self.assertEqual(len(steps), policy.TASKS * policy.STEPS)
        tasks = [steps[n:n + policy.STEPS] for n in range(0, len(steps), policy.STEPS)]
        self.assertFalse(any(any(step) for task in tasks[len(rules):] for step in task))
        return [[step for step in task if step[0]] for task in tasks[:len(rules)]]

    def test_the_policies_of_the_repository_follow_one_another_in_any_order(self):
        rules = [policy.load(path) for path in sorted(policy.POLICIES.glob("*.toml"))]
        rules = [p for p in rules if p.labels]
        for first in rules:
            for second in rules:
                self.tables(*[first, second] * (policy.TASKS // 2))

    def test_no_two_tasks_have_an_agent_a_store_or_a_badge_in_common(self):
        c = policy.C
        tasks = self.tables(*[policy.named("private-file")] * policy.TASKS)
        self.assertEqual([{step[4] for step in task} for task in tasks],
                         [{AGENT + n} for n in range(policy.TASKS)])
        stores = [{step[5] for step in task if step[1] == GRANT and step[5] >= c.TASK_WORKSPACE} for task in tasks]
        self.assertEqual([len(s) for s in stores], [3] * policy.TASKS)
        self.assertEqual(len(set().union(*stores)), 3 * policy.TASKS)
        badges = [(step[5], step[7] if step[1] == MINT else step[6])
                  for task in tasks for step in task if step[1] in (MINT, DECLASSIFY)]
        self.assertEqual(len(badges), len(set(badges)))

    def test_one_task_has_the_table_that_it_had_alone(self):
        p = policy.named("public")
        self.assertEqual(policy.tables([p])[:policy.STEP.size * policy.STEPS], p.table())

    def test_tasks_that_cannot_follow_one_another(self):
        public, unlabelled = policy.named("public"), policy.named("unconstrained")
        mint_step = next(s for s in public.steps if s.op == "mint")
        many = dataclasses.replace(public, steps=(mint_step,) * 40)
        for why, *rules in (
                ("1 to 6 tasks, and not 7", *[public] * 7), ("1 to 6 tasks, and not 0",),
                ("has to be the only one", public, unlabelled), ("has to be the only one", unlabelled, public),
                ("only the first task has an outbox", public, parse(grant("outbox"))),
                ("without steps", public, dataclasses.replace(public, steps=()))):
            with self.subTest(why), self.assertRaisesRegex(policy.PolicyError, why):
                policy.check_all(rules)
        with self.assertRaisesRegex(policy.PolicyError, "too many badges for model-buffer"):
            policy.tables([many] * 3)


class Refusals(unittest.TestCase):
    def refused(self, why: str, *steps: str, **keys) -> None:
        with self.assertRaisesRegex(policy.PolicyError, why):
            parse(*steps, **keys)

    def test_the_monitor_would_refuse_it(self):
        self.refused("selects a buffer that agent does not have", mint("web", "web-buffer"))
        self.refused("is tainted", grant("vault", "read", when="plan"),
                     grant("web-buffer", "read", when="plan"), mint("web", "web-buffer", when="plan"))
        self.refused("cannot add rights", step("narrow", when="second-prompt", cap="model", rights=["read"]))
        self.refused("is not an endpoint", step("mint", object="model-buffer", rights=["call"], buffer="model-buffer"))
        self.refused("is an endpoint", grant("web"))

    def test_the_kernel_would_refuse_it(self):
        self.refused("needs the read right", grant("outbox", "write"))
        self.refused("can only call", step("mint", object="model", rights=["read", "call"], buffer="model-buffer"))

    def test_an_earlier_step_would_be_useless(self):
        self.refused("cuts it off", grant("web-buffer"), mint("web", "web-buffer"), grant("vault", "read"))

    def test_a_step_that_depends_on_one_that_may_not_happen(self):
        # Not every task has a second prompt.
        self.refused("has not been carried out", grant("outbox", when="second-prompt", as_="box"),
                     step("revoke", when="last-call", cap="box"))
        self.refused("was revoked", step("revoke", when="last-call", cap="workspace"),
                     step("narrow", when="last-call", cap="workspace", rights=["read"]))

    def test_the_agent_needs_its_task_and_the_model(self):
        for left_out, why in ((0, "read brief"), (1, "read workspace"), (3, "needs the model")):
            steps = NEEDED[:left_out] + NEEDED[left_out + 1:]
            with self.assertRaisesRegex(policy.PolicyError, why):
                policy.parse('title = "a test"\n' + "\n".join(steps))

    def test_mistakes_in_the_file(self):
        self.refused("no object 'valut'", grant("valut", "read"))
        self.refused("does not use", mint("web", "model-buffer"))
        self.refused("unknown rights: reed", grant("outbox", "reed"))
        self.refused("unknown when 'later'", grant("outbox", when="later"))
        self.refused("unknown op 'give'", step("give", object="outbox"))
        self.refused("given to 'probe'", grant("outbox", holder="probe"))
        self.refused("have to come before", grant("outbox", when="last-call"), grant("vault", "read", when="plan"))
        self.refused("needs buffer", step("mint", object="web", rights=["call"]))
        self.refused("does not take badge", grant("outbox", badge=1))
        self.refused("not a new name", grant("outbox", as_="workspace"))
        self.refused("no earlier step", step("revoke", cap="nothing"))
        self.refused("unknown key", head='title = "a test"\nlabel = true\n')
        self.refused("needs a `title`", head="")
        self.refused("more than 48 steps", *[step("taint", labels=[])] * 45)

    def test_no_policy_can_use_all_the_slots_of_a_domain(self):
        """The proofs about whole runs need this. Each step runs once and issues one capability at most
        (docs/spec/sandbox.md, "How many capabilities a domain can be given")."""
        core = (ROOT / "sandbox/monitor/include/agentic/core.h").read_text()
        slots = int(re.search(r"AGENTIC_MAX_SLOTS (\d+)u", core).group(1))
        self.assertLessEqual(policy.STEPS, slots)

    def test_too_many_endpoints(self):
        self.refused("more than 8 endpoints", *[mint("model", "model-buffer")] * 8)


if __name__ == "__main__":
    unittest.main()
