"""Tests for the suite of proved theorems, and for evaluation without a model."""

from __future__ import annotations

import sys
import threading
import time
import tomllib
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from proofs.prover import theorems  # noqa: E402
from proofs.prover.evaluate import (  # noqa: E402
    AUTOMATION_TACTICS,
    automation_config,
    build_automation_backend,
    build_replay_backend,
    default_ablation_configs,
    load_suite,
    run_ablation_suite,
)
from proofs.prover.isabelle_backend import CheckResult, IsabelleServerPool  # noqa: E402
from proofs.prover.orchestrator import Orchestrator, assemble_theory  # noqa: E402

SUITE = ROOT / "benchmarks" / "proving" / "theorem_suite.toml"
DEV_SUITE = SUITE.with_name("dev_suite.toml")


def setUpModule():
    global OBLIGATIONS
    OBLIGATIONS = load_suite(SUITE)[1]


class TheoremSuiteTests(unittest.TestCase):
    def test_it_holds_every_proved_theorem_about_the_model(self):
        plan = tomllib.loads(theorems.PLAN.read_text(encoding="utf-8"))
        proved = [t["id"] for t in plan["theorem"] if t["status"] == "proved" and not t["theory"].startswith("Agentic_C_")]
        self.assertEqual([ob.id for ob in OBLIGATIONS], proved)

    def test_neither_the_theorem_nor_anything_later_can_be_used(self):
        for ob in OBLIGATIONS:
            self.assertNotIn(f"theorem {ob.name}", ob.theory_prefix)
            self.assertNotIn(ob.name, {p.name for p in ob.premises.search(ob.statement, top_k=10_000)})
            # The cut theory must not import the session's copy of the theory it was cut from.
            source = next(t["theory"] for t in tomllib.loads(theorems.PLAN.read_text(encoding="utf-8"))["theorem"]
                          if t["id"] == ob.id)
            self.assertNotIn(f"Agentic_seL4.{source}", ob.theory_prefix.split("begin", 1)[0])

    def test_no_prompt_holds_the_recorded_proof(self):
        prover = Orchestrator(isabelle=mock.Mock(), llm=mock.Mock(), config=default_ablation_configs()[0])
        for ob in OBLIGATIONS:
            prompt = prover._build_prompt(ob, role="worker", strategy="s", retrieved=[])
            self.assertTrue(ob.recorded_proof)
            self.assertNotIn(ob.recorded_proof, prompt)


class NoModelTests(unittest.TestCase):
    def _ask(self, prompt: str, strategy: str) -> str:
        return build_automation_backend().generate(role="worker", strategy=strategy, prompt=prompt).text

    def test_automation_tries_tactics_then_sledgehammer(self):
        self.assertEqual(self._ask('Statement:\nlemma x: "True"', "blast"), "by blast")
        self.assertEqual(self._ask('Statement:\nlemma x: assumes "A" shows "A"', "auto"), "using assms by auto")
        hinted = 'Statement:\nlemma x: "True"\n\nPrevious attempt diagnostics:\n  Sledgehammer hints:\n    - by (metis a)\n    - by simp\n'
        self.assertEqual([self._ask(hinted, t) for t in AUTOMATION_TACTICS[:3]], ["by (metis a)", "by simp", "by (metis a)"])
        # A suggestion for the first of several goals leaves the others to the strategy's tactic.
        several = 'Statement:\nlemma x: assumes "A" shows "A" and "A"\n\nPrevious attempt diagnostics:\n  Sledgehammer hints:\n    - apply (metis a)\n'
        self.assertEqual(self._ask(several, "auto"), "using assms apply (metis a) using assms by auto")

    def test_replay_answers_with_the_recorded_proof(self):
        checked = []
        isabelle = mock.Mock(check_snippet=lambda name, source, **_: checked.append(source) or CheckResult(ok=True))
        prover = Orchestrator(isabelle=isabelle, llm=build_replay_backend(OBLIGATIONS), config=automation_config())
        prover.prove("run", OBLIGATIONS[0])
        self.assertIn(assemble_theory(OBLIGATIONS[0], OBLIGATIONS[0].recorded_proof), checked)


class ParallelTests(unittest.TestCase):
    def test_parallel_obligations_give_the_same_results_in_order(self):
        one, many = (
            run_ablation_suite(suite_path=DEV_SUITE, configs=default_ablation_configs(), parallel=n) for n in (1, 5)
        )
        for a, b in zip(one["experiments"], many["experiments"], strict=True):
            for key in ("solved", "pass_at_1", "attempts_total", "failure_taxonomy", "by_difficulty"):
                self.assertEqual(a[key], b[key])
        self.assertEqual(many["obligations_finished"], many["obligations_planned"])

    def test_the_pool_limits_the_checks_that_run_at_once(self):
        running, most, lock = 0, 0, threading.Lock()

        def check(*_args, **_kwargs):
            nonlocal running, most
            with lock:
                running += 1
                most = max(most, running)
            time.sleep(0.02)
            with lock:
                running -= 1
            return CheckResult(ok=True)

        pool = IsabelleServerPool([mock.Mock(check_snippet=check)] * 2, max_parallel=2)
        threads = [threading.Thread(target=pool.check_snippet, args=("T", "")) for _ in range(8)]
        for thread in threads:
            thread.start()
        for thread in threads:
            thread.join()
        self.assertEqual(most, 2)


if __name__ == "__main__":
    unittest.main()
