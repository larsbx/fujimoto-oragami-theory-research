#!/usr/bin/env python3
"""Soundness against exhaustive enumeration, pinned ladder verdicts and checker tamper controls."""
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
import json
import random
import unittest

from context_certificate import (INSTANCE_SCHEMA, Instance, evaluate, exhaustive_min_margins,
                                 lean_witness)
from check_context_certificate import Rejected, check

INSTANCES = Path(__file__).resolve().parents[1] / "context-certificate" / "instances"


def ladder(f):
    return json.loads((INSTANCES / f"ladder-f{f}.json").read_text())


def random_raw(rng, bits):
    def r(den=4, lo=-3, hi=3):
        return str(Q(rng.randint(lo * den, hi * den), den))
    return dict(schema=INSTANCE_SCHEMA, name="random", synthetic=True,
                A=[[r(8, -1, 1) for _ in range(2)] for _ in range(2)],
                B=[[r() for _ in range(2)] for _ in range(2)], c=[r() for _ in range(2)],
                W=[[r() for _ in range(2)] for _ in range(3)], u=[r() for _ in range(3)],
                embedding=[[r() for _ in range(2)] for _ in range(4)], h0=["0", "0"],
                tokens=[rng.randrange(4) for _ in range(3)], frac_bits=bits)


class Soundness(unittest.TestCase):
    def test_every_verdict_agrees_with_exhaustive_truth(self):
        rng, seen, cases = random.Random(20261216), set(), 0
        while cases < 400:
            raw = random_raw(rng, [rng.randrange(4) for _ in range(3)])
            try:
                inst = Instance(raw)
                cert = evaluate(inst)
            except ValueError:
                continue
            cases += 1
            truth = exhaustive_min_margins(inst, cert["target"])
            flips = any(m <= 0 for m in truth.values())
            seen.add((cert["decision"], flips))
            if cert["decision"] == "accept":
                self.assertFalse(flips, raw)
            if cert["decision"] == "refuse":
                self.assertTrue(flips, raw)
            for row in cert["competitors"]:
                self.assertLessEqual(Q(row["lower"]), truth[row["k"]], raw)
                self.assertLessEqual(Q(row["width"]), Q(row["interval_width"]), raw)
                if "realized" in row:
                    self.assertLessEqual(truth[row["k"]], Q(row["realized"]), raw)
            self.assertEqual(check(cert, raw), cert["decision"])
        # Both sources of incompleteness occur: a loose box and a missed witness.
        self.assertTrue({("accept", False), ("refuse", True),
                         ("unresolved", False), ("unresolved", True)} <= seen, seen)


class Ladder(unittest.TestCase):
    def test_pinned_verdicts_and_truth(self):
        expected = {0: ("refuse", 0, [], "-1"), 1: ("unresolved", None, [0], "0"),
                    2: ("unresolved", None, [0], "1/16"), 3: ("accept", None, [], "7/32")}
        for f, (decision, refuting, open_, truth0) in expected.items():
            raw = ladder(f)
            inst = Instance(raw)
            cert = evaluate(inst)
            self.assertEqual(cert["target"], 2)
            self.assertEqual((cert["decision"], cert["refuting_competitor"], cert["open_competitors"]),
                             (decision, refuting, open_))
            self.assertEqual(str(exhaustive_min_margins(inst, 2)[0]), truth0)
            self.assertEqual(check(cert, raw), decision)

    def test_correlated_width_accepts_where_intervals_cannot(self):
        row = evaluate(Instance(ladder(3)))["competitors"][0]
        self.assertEqual((row["nominal_margin"], row["width"], row["interval_width"]),
                         ("1793/4096", "759/2048", "977/2048"))
        self.assertGreater(Q(row["nominal_margin"]) - Q(row["width"]), 0)
        self.assertLess(Q(row["nominal_margin"]) - Q(row["interval_width"]), 0)

    def test_width_scales_with_step(self):
        widths = [Q(evaluate(Instance(ladder(f)))["competitors"][0]["width"]) for f in range(4)]
        self.assertEqual([widths[f] / widths[f + 1] for f in range(3)], [2, 2, 2])

    def test_lean_export_only_for_decided_verdicts(self):
        for f in (0, 3):
            text = lean_witness(Instance(ladder(f)), evaluate(Instance(ladder(f))))
            self.assertIn("decide +kernel", text)
            self.assertNotIn("native_decide", text)
            self.assertNotIn("sorry", text)
        with self.assertRaises(ValueError):
            lean_witness(Instance(ladder(2)), evaluate(Instance(ladder(2))))


class Refusals(unittest.TestCase):
    def test_out_of_scope_instances_are_refused(self):
        for key in ("softmax", "layer_norm", "logit_rounding"):
            raw = ladder(3)
            raw[key] = True
            with self.assertRaises(ValueError):
                Instance(raw)
        raw = ladder(3)
        raw["h0"] = ["1/16", "0"]
        with self.assertRaises(ValueError):
            Instance(raw)


class CheckerControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = {f: ladder(f) for f in range(4)}
        cls.cert = {f: evaluate(Instance(cls.raw[f])) for f in range(4)}

    def rejects(self, cert, raw, fragment):
        with self.assertRaises(Rejected) as ctx:
            check(cert, raw)
        self.assertIn(fragment, str(ctx.exception))

    def test_substituted_weight(self):
        raw = deepcopy(self.raw[3])
        raw["W"][2][0] = "-1/8"
        self.rejects(self.cert[3], raw, "hash")

    def test_omitted_and_reordered_steps(self):
        raw = deepcopy(self.raw[3])
        raw["tokens"], raw["frac_bits"] = raw["tokens"][:2], raw["frac_bits"][:2]
        self.rejects(self.cert[3], raw, "hash")
        raw = deepcopy(self.raw[3])
        raw["tokens"] = raw["tokens"][::-1]
        self.rejects(self.cert[3], raw, "hash")

    def test_altered_rounding_in_witness(self):
        cert = deepcopy(self.cert[0])
        cert["competitors"][0]["witness"][0][0] = "nearest"
        self.rejects(cert, self.raw[0], "faithful")

    def test_flipped_witness_bit_changes_the_replay(self):
        cert = deepcopy(self.cert[0])
        row = cert["competitors"][0]["witness"][2]
        row[0] = "ceil" if row[0] == "floor" else "floor"
        self.rejects(cert, self.raw[0], "realized")

    def test_forged_unresolved_to_accept(self):
        cert = deepcopy(self.cert[2])
        cert.update(decision="accept", open_competitors=[])
        self.rejects(cert, self.raw[2], "does not follow")

    def test_forged_lower_bound(self):
        cert = deepcopy(self.cert[2])
        cert["competitors"][0]["lower"] = "1/4096"
        self.rejects(cert, self.raw[2], "lower")

    def test_stale_source_and_cross_instance(self):
        cert = deepcopy(self.cert[3])
        cert["source_base"] = "3da6db737e53676e52354ee586f8a782b66d04ed"
        self.rejects(cert, self.raw[3], "source")
        self.rejects(self.cert[3], self.raw[2], "hash")

    def test_duplicate_or_missing_competitors(self):
        cert = deepcopy(self.cert[3])
        cert["competitors"].append(deepcopy(cert["competitors"][0]))
        self.rejects(cert, self.raw[3], "competitor set")
        cert = deepcopy(self.cert[3])
        cert["competitors"].pop()
        self.rejects(cert, self.raw[3], "competitor set")

    def test_unknown_report_keys(self):
        cert = deepcopy(self.cert[3])
        cert["trusted"] = True
        self.rejects(cert, self.raw[3], "keys")


if __name__ == "__main__":
    unittest.main()
