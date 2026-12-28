"""Tests for the checks that scripts/progress.py makes on the register."""

from __future__ import annotations

import sys
import unittest
import xml.etree.ElementTree as ET
from datetime import date
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import progress  # noqa: E402


class RedTeamIssues(unittest.TestCase):
    def validate(self, **fields):
        plan = progress.load_plan()
        issue = {"id": "RT-001", "title": "t", "reported": date(2027, 5, 2)} | fields
        progress.validate(plan | {"redteam_issue": [issue]})

    def test_a_finding_needs_a_scenario_that_exists(self):
        self.validate(scenario="EXF-001")
        for fields in ({}, {"scenario": "EXF-999"}):
            with self.assertRaisesRegex(progress.PlanError, "RT-001: no scenario"):
                self.validate(**fields)


class HeadlineBadges(unittest.TestCase):
    def setUp(self):
        self.ctx = progress.Context(progress.load_plan())

    def test_an_unexpected_escape_shows(self):
        self.ctx.sel4["summary"] |= {"attacks": 24, "escapes": 4, "escapes_known_limitation": 3}
        svg, alt = progress.headline_badges(self.ctx)["containment"]
        self.assertIn("20/24", alt)
        self.assertIn("1 UNEXPECTED ESCAPE", alt)
        self.assertIn(progress.badges.BAD, svg)

    def test_every_badge_is_well_formed(self):
        for svg, _ in progress.headline_badges(self.ctx).values():
            ET.fromstring(svg)

    def test_a_range_covers_every_model(self):
        self.assertEqual(progress._range([(130, 160), (132, 160), (145, 160)]), "81–91%")
        self.assertEqual(progress._range([(1, 2), (1, 2)]), "50%")


if __name__ == "__main__":
    unittest.main()
