#!/usr/bin/env python3
"""Diagonal-SSM certificates: exhaustive soundness, agreement with the general affine
certificate, screen soundness and independent-checker tamper controls. No download."""
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
import unittest

import numpy as np

import context_certificate as general
from context_certificate_ssm import (ExactMatrix, Instance, evaluate, kappa, readout_vector, screen,
                                     trajectory)
from check_context_certificate_ssm import Rejected, check


def tiny(rng, T=3, di=2, ds=2, dm=3, V=4, constant=False):
    def f32(*s, lo=-1.0, hi=1.0):
        return rng.uniform(lo, hi, s).astype(np.float32).astype(np.float64)
    Abar = f32(1, di, ds, lo=0.3, hi=1.0).repeat(T, 0) if constant else f32(T, di, ds, lo=0.3, hi=1.0)
    return dict(Abar=Abar, drive=f32(T, di, ds, lo=-2, hi=2), C=f32(ds), Du=f32(di), gate=f32(di),
                Wout=f32(dm, di), resid=f32(dm), g=f32(dm, lo=0.5, hi=1.5), L=f32(V, dm, lo=-2, hi=2))


def exhaustive(inst, j):
    W = ExactMatrix(inst.a["Wout"])
    Ls = [[Q(float(x)) for x in row] for row in inst.a["L"]]
    n = inst.di * inst.ds
    best = {}
    for bits in product(("floor", "ceil"), repeat=n * inst.T):
        y = readout_vector(inst, trajectory(inst, lambda t, p: bits[t * n + p]), W)
        z = [sum((a * b for a, b in zip(row, y)), Q(0)) for row in Ls]
        for k in range(inst.V):
            if k != j:
                best[k] = min(best.get(k, z[j] - z[k]), z[j] - z[k])
    return best


def as_general(arr, bits):
    """The same model as a context_certificate instance with a full diag(Abar) matrix."""
    T, di, ds = arr["Abar"].shape
    d = di * ds
    q = lambda x: str(Q(float(x)))
    A = np.diag(arr["Abar"][0].ravel())
    M = np.zeros((di, d))  # v = M h, M[c, (c,n)] = gate[c] C[n]
    for c in range(di):
        M[c, c * ds:(c + 1) * ds] = arr["gate"][c] * arr["C"]
    Wg = [[Q(float(arr["L"][k][i])) * Q(float(arr["g"][i])) for i in range(arr["L"].shape[1])]
          for k in range(arr["L"].shape[0])]
    WoutQ = [[Q(float(x)) for x in row] for row in arr["Wout"]]
    MQ = [[Q(float(arr["gate"][c])) * Q(float(arr["C"][n])) if p // ds == c and p % ds == n else Q(0)
           for p in range(d) for n in [p % ds]] for c in range(di)]
    WM = [[sum((WoutQ[i][c] * MQ[c][p] for c in range(di)), Q(0)) for p in range(d)] for i in range(len(WoutQ))]
    Wfull = [[sum((row[i] * WM[i][p] for i in range(len(row))), Q(0)) for p in range(d)] for row in Wg]
    off = [Q(float(r)) + sum((WoutQ[i][c] * Q(float(arr["gate"][c])) * Q(float(arr["Du"][c]))
                              for c in range(di)), Q(0)) for i, r in enumerate(arr["resid"])]
    u = [sum((row[i] * off[i] for i in range(len(row))), Q(0)) for row in Wg]
    return dict(schema=general.INSTANCE_SCHEMA, name="ssm-as-affine", synthetic=True,
                A=[[q(x) for x in row] for row in A], B=[[str(int(i == k)) for k in range(d)] for i in range(d)],
                c=["0"] * d, W=[[str(x) for x in row] for row in Wfull], u=[str(x) for x in u],
                embedding=[[q(x) for x in arr["drive"][t].ravel()] for t in range(T)], h0=["0"] * d,
                tokens=list(range(T)), frac_bits=bits)


class Soundness(unittest.TestCase):
    def test_verdicts_agree_with_exhaustive_truth(self):
        rng = np.random.default_rng(20261216)
        for _ in range(30):
            inst = Instance(tiny(rng), dict(frac_bits=[int(rng.integers(0, 4))] * 3))
            r = evaluate(inst)
            truth = exhaustive(inst, r["target"])
            flips = any(v <= 0 for v in truth.values())
            if r["decision"] == "accept":
                self.assertFalse(flips)
            if r["decision"] == "refuse":
                self.assertTrue(flips)
            for row in r["exact_rivals"]:
                self.assertLessEqual(Q(row["lower"]), truth[row["k"]])

    def test_screen_never_clears_an_uncleared_rival(self):
        rng = np.random.default_rng(7)
        for _ in range(60):
            arr = tiny(rng, V=12)
            inst = Instance(arr, dict(frac_bits=[int(rng.integers(0, 8))] * 3))
            W = ExactMatrix(inst.a["Wout"])
            y = readout_vector(inst, trajectory(inst, lambda t, p: None), W)
            kap = kappa(inst)
            j = int(np.argmax(inst.a["L"] @ np.array([float(x) for x in y])))
            cleared, _ = screen(inst, y, kap, j)
            g = [Q(float(x)) for x in inst.a["g"]]
            for k in np.flatnonzero(cleared):
                lk = [Q(float(a)) - Q(float(b)) for a, b in zip(inst.a["L"][j], inst.a["L"][k])]
                m = sum((a * b for a, b in zip(lk, y)), Q(0))
                q = W.apply_t([x * l for x, l in zip(g, lk)])
                self.assertGreater(m - sum((abs(a) * b for a, b in zip(q, kap)), Q(0)), 0)


class Agreement(unittest.TestCase):
    def test_constant_transition_matches_general_certificate(self):
        rng = np.random.default_rng(3)
        for _ in range(12):
            arr = tiny(rng, constant=True)
            bits = [int(rng.integers(0, 5))] * 3
            ssm = evaluate(Instance(arr, dict(frac_bits=bits)), max_exact=10 ** 6)
            gen = general.evaluate(general.Instance(as_general(arr, bits)))
            self.assertEqual(ssm["target"], gen["target"])
            if ssm["decision"] != "refuse":  # the SSM producer stops at the first refutation
                self.assertEqual(ssm["decision"], gen["decision"])
            widths = {r["k"]: r["width"] for r in gen["competitors"]}
            for row in ssm["exact_rivals"]:
                self.assertEqual(row["width"], widths[row["k"]])


class CheckerControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        rng = np.random.default_rng(11)
        cls.cases = {}
        while len(cls.cases) < 3:
            arr = tiny(rng, V=6)
            bits = int(rng.integers(0, 6))
            meta = dict(frac_bits=[bits] * 3)
            r = evaluate(Instance(arr, meta))
            cls.cases.setdefault(r["decision"], (r, arr, meta))

    def test_all_verdicts_pass(self):
        for decision, (r, arr, meta) in self.cases.items():
            self.assertEqual(check(r, arr, meta), decision)

    def test_tampering_is_rejected(self):
        r, arr, meta = self.cases["accept"]
        bad = deepcopy(arr)
        bad["drive"][0, 0, 0] += 0.25
        with self.assertRaises(Rejected):
            check(r, bad, meta)
        with self.assertRaises(Rejected):
            check(r, arr, dict(frac_bits=[0] * 3))
        forged = deepcopy(self.cases["unresolved"][0])
        forged.update(decision="accept", open_competitors=[], unexamined=0)
        with self.assertRaises(Rejected):
            check(forged, *self.cases["unresolved"][1:])
        forged = deepcopy(self.cases["refuse"][0])
        row = next(x for x in forged["exact_rivals"] if x["k"] == forged["refuting_competitor"])
        row["realized"] = "1"
        with self.assertRaises(Rejected):
            check(forged, *self.cases["refuse"][1:])


if __name__ == "__main__":
    unittest.main()
