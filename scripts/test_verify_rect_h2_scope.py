#!/usr/bin/env python3
"""Tests for the scope selector. No Lean proof or kernel result is implied."""
import unittest
from verify_rect_h2 import select_modules

PLAN = [
    ("A", "N", ["a"], []),
    ("B", "N", ["b"], ["A"]),
    ("C", "N", ["c"], []),
    ("D", "N", ["d"], ["B", "C"]),
    ("E", "N", ["e"], ["D"]),
]


def names(plan):
    return [m[0] for m in plan]


class ScopeTests(unittest.TestCase):
    def test_full(self):
        self.assertEqual(names(select_modules(PLAN, None)), ["A", "B", "C", "D", "E"])

    def test_transitive_closure(self):
        self.assertEqual(names(select_modules(PLAN, ["D"])), ["A", "B", "C", "D"])

    def test_focus(self):
        self.assertEqual(names(select_modules(PLAN, ["D", "B", "B"], True)), ["B", "D"])

    def test_unknown(self):
        with self.assertRaises(ValueError):
            select_modules(PLAN, ["bad"], True)

    def test_empty_focus(self):
        with self.assertRaises(ValueError):
            select_modules(PLAN, [], True)


if __name__ == "__main__":
    unittest.main()
