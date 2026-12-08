#!/usr/bin/env python3
"""Exact-search certificate controls, independent of the Lean positive replay."""
from copy import deepcopy
from dataclasses import replace
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
import re
import tempfile
import unittest

from calibration_profiles import ProfileSettings, DEFAULT_HALF, DEFAULT_DIVISION, select
from calibration_selector import replay, reachable
from calibration_search_certificate import (
    CASES, Leaf, OPS, bind_settings, catalogue, certificate_source, module_files, shortlex,
)
from check_calibration_profiles import parse_settings, reconstruct_layers, transition


def literal_words(s):
    """No deduplication or normal form assumption; include cancelling flips."""
    settings = parse_settings(s.data())
    layers = [{} for _ in range(s.count_budget + 1)]

    def visit(x, n, w):
        old = layers[n].get(x)
        if old is None or shortlex(w) < shortlex(old):
            layers[n][x] = w
        if len(w) == 2 * s.count_budget + 3:
            return
        for op in OPS:
            y = transition(x, op, n, settings)
            if y is not None:
                visit(y, n + int(op != "flip"), w + (op,))

    visit((Q(1), Q(1), Q(1), 0), 0, ())
    return layers


class SearchCertificateTests(unittest.TestCase):
    def test_default_full_maps_and_parent_prefixes(self):
        s = CASES["fraction"]
        root, nodes, pointers = catalogue(s, 24)
        counts = [0] * 9
        states = {}
        for node in nodes:
            if isinstance(node, Leaf):
                counts[node.depth] += len(node.states)
                states.update({r.key(): r for r in node.states})
        self.assertEqual(counts, [2, 2, 8, 32, 128, 416, 1344, 1856, 4736])
        self.assertEqual(len(pointers), len(states))
        self.assertEqual(len(states), 8524)
        for x in states.values():
            self.assertLessEqual(len(x.program), 2 * x.count + 1)
            if x.program:
                parent = replay(x.program[:-1], s)[-1]
                self.assertEqual(states[parent.key()].program, parent.program)
            for op in OPS:
                y = x.advance(op, s)
                if y is not None:
                    self.assertIn(y.key(), states)
                    self.assertLessEqual(shortlex(states[y.key()].program), shortlex(y.program))

    def test_literal_short_words_including_flip_pairs(self):
        for depth, errors, costs in [(0, False, (3, 1)), (2, True, (3, 1)), (3, False, (1, 1))]:
            with self.subTest(depth=depth, errors=errors, costs=costs):
                s = replace(ProfileSettings(), count_budget=depth, paper_budget=6,
                            half_profile_mm=DEFAULT_HALF[:depth] if errors else (Q(0),) * depth,
                            division_profile_mm=DEFAULT_DIVISION[:depth] if errors else (Q(0),) * depth,
                            division_cost=costs[0], half_cost=costs[1])
                self.assertEqual(literal_words(s), [l for _, l in reconstruct_layers(parse_settings(s.data()))])
                if depth == 3:
                    self.assertEqual(literal_words(s)[1][Q(1, 2), Q(1, 2), Q(1, 2), 1], ("far",))

    def test_distinct_intervals_same_nominal_and_charges(self):
        s = replace(ProfileSettings(), count_budget=4, paper_budget=9,
                    half_profile_mm=DEFAULT_HALF[:4], division_profile_mm=DEFAULT_DIVISION[:4])
        a = replay(("half", "half", "near", "near"), s)[-1]
        b = replay(("far", "far", "half", "half"), s)[-1]
        self.assertEqual((a.ideal, a.count, a.paper), (b.ideal, b.count, b.paper))
        self.assertNotEqual(a.key(), b.key())
        _, _, pointers = catalogue(s)
        self.assertIn(a.key(), pointers)
        self.assertIn(b.key(), pointers)

    def test_explicit_expected_question_refuses_coherent_substitution(self):
        s = replace(ProfileSettings(), count_budget=1, half_profile_mm=(Q(".1"),), division_profile_mm=(Q(".3"),))
        for altered in (replace(s, tolerance_mm=Q(30)), replace(s, target_kind="nominal_distance"),
                        replace(s, half_profile_mm=(Q(".2"),))):
            other = select(altered)
            with self.assertRaisesRegex(ValueError, "settings substitution"):
                bind_settings(other, s.data())

    def test_v2_omission_and_substituted_objective_refused(self):
        s = replace(ProfileSettings(), count_budget=2, half_profile_mm=DEFAULT_HALF[:2],
                    division_profile_mm=DEFAULT_DIVISION[:2])
        cert = select(s)
        for mutate in (
            lambda c: c["pareto"].pop(),
            lambda c: c["states_by_paid_level"].__setitem__(1, 0),
            lambda c: c["pareto"][-1].update(total_bound_mm="0"),
            lambda c: c.update(source_base="0"*40),
        ):
            other = deepcopy(cert)
            mutate(other)
            with self.assertRaises(ValueError):
                certificate_source(other, s.data())

    def test_reproducible_module_partition(self):
        s = replace(ProfileSettings(), count_budget=2, half_profile_mm=DEFAULT_HALF[:2],
                    division_profile_mm=DEFAULT_DIVISION[:2])
        cert = select(s)
        source = certificate_source(cert, s.data(), 2)
        self.assertEqual(source, certificate_source(cert, s.data(), 2))
        self.assertNotIn("native_decide", source)
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            files = module_files(source, root, 2)
            manifest = json.loads((root/"manifest.json").read_text())
            self.assertEqual(manifest["source_sha256"], sha256(source.encode()).hexdigest())
            for path, row in zip(files, manifest["modules"], strict=True):
                self.assertEqual(str(path.relative_to(root)), row["path"])
                self.assertEqual(sha256(path.read_bytes()).hexdigest(), row["sha256"])
            checks = []
            for p in files:
                checks.extend(re.findall(r"^(?:private )?theorem (checked_b\d+) :", p.read_text(), re.M))
            expected = re.findall(r"^private theorem (checked_b\d+) :", source, re.M)
            self.assertEqual(sorted(checks), sorted(expected))
            with self.assertRaisesRegex(ValueError, "empty"):
                module_files(source, root, 2)

    def test_inventory_complete(self):
        root = Path(__file__).resolve().parents[2]
        expected = set()
        for name in ("CalibrationSearch", "CalibrationSearchCertificate", "CalibrationSearchTolerance"):
            text = (root/"FujimotoOrigami"/(name+".lean")).read_text()
            expected.update("Fujimoto.Calibration.Search."+n for n in re.findall(r"^theorem (\S+)",text,re.M))
        actual = re.findall(r"^#print axioms (\S+)$",Path(__file__).with_name("calibration_search_axioms.lean").read_text(),re.M)
        self.assertEqual(len(actual), len(set(actual)))
        self.assertEqual(set(actual), expected)


if __name__ == "__main__":
    unittest.main(verbosity=2)
