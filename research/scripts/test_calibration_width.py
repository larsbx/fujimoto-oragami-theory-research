#!/usr/bin/env python3
"""Exact width correlations, independent dimensional arithmetic and refusal controls."""
from copy import deepcopy
from dataclasses import replace
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import re
import unittest

from calibration_profiles import ProfileSettings,select,DEFAULT_HALF,DEFAULT_DIVISION
from calibration_selector import reachable
from calibration_search_certificate import CASES
from calibration_width import evaluate,verify,normalized_box,dimensional_box,step_profile


class WidthTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.s=CASES["fraction"];cls.c=select(cls.s)
        cls.report=evaluate(cls.c,cls.s.data(),8)

    def test_default_x7_sharp_distance_mesh(self):
        r=self.report
        self.assertEqual(r["program"],["half","half","far","half","half","flip"])
        self.assertEqual(r["fixed_distance_worst_mm"],"375557/372200")
        self.assertEqual(r["fraction_lower_mm"],"77797/372200")
        self.assertEqual(r["fraction_exact_mm"],"77797/372200")
        self.assertEqual(r["fraction_upper_mm"],"313049/1488800")
        self.assertEqual(r["fraction_gap_mm"],"1/800")
        self.assertLess(Q(r["fixed_distance_worst_mm"]),Q(r["previous_fixed_distance_bound_mm"]))
        self.assertLess(Q(r["fraction_upper_mm"]),Q(r["previous_fraction_bound_mm"]))
        self.assertLessEqual(Q(r["fraction_exact_mm"]),Q("0.21"))
        self.assertLess(Q("0.21"),Q(r["previous_fraction_bound_mm"]))
        self.assertLessEqual(Q(r["fixed_distance_worst_mm"]),Q("1.01"))
        self.assertLess(Q("1.01"),Q(r["previous_fixed_distance_bound_mm"]))
        verify(r,self.c,self.s.data(),depth=8)

    def test_x5_and_degenerate_width(self):
        r=evaluate(self.c,self.s.data(),8,["half","half","far"])
        self.assertEqual(r["fixed_distance_worst_mm"],"11279/9430")
        self.assertEqual(r["fraction_lower_mm"],"7371/18610")
        self.assertEqual(r["fraction_exact_mm"],"7371/18610")
        self.assertEqual(r["fraction_upper_mm"],"591541/1488800")
        s=replace(self.s,length_lo_mm=Q(150),length_hi_mm=Q(150))
        c=select(s);r=evaluate(c,s.data(),2,["half","half","far"])
        self.assertEqual(r["fixed_distance_worst_mm"],r["fraction_lower_mm"])
        self.assertEqual(r["fraction_upper_mm"],r["fraction_lower_mm"])
        self.assertEqual(r["previous_fixed_distance_bound_mm"],r["fixed_distance_worst_mm"])

    def test_exact_physical_corner_replay(self):
        w=self.report["program"];profile,_,_=step_profile(self.s,w);t=self.s.target
        for L in (Q(149),Q("149.25"),Q(150),Q("150.75"),Q(151)):
            actuals=[]
            for signs in product((-1,1),repeat=5):
                d=L;k=0
                for op,e in profile:
                    if op=="flip":d=L-d;continue
                    if op=="half":d/=2
                    elif op=="near":d=L*d/(L+d)
                    else:d=L*L/(L+d)
                    d+=e*signs[k];k+=1
                    self.assertTrue(0<=d<=L)
                self.assertLessEqual(abs(d-120),Q(self.report["fixed_distance_worst_mm"]))
                self.assertLessEqual(abs(d-L*t),Q(self.report["fraction_upper_mm"]))
                actuals.append(d)
            self.assertEqual((min(actuals),max(actuals)),dimensional_box(profile,L))
        L,d=map(Q,self.report["fixed_distance_attainer"])
        self.assertEqual(abs(d-120),Q(self.report["fixed_distance_worst_mm"]))

    def test_all_short_states_width_relation(self):
        s=replace(self.s,count_budget=4,half_profile_mm=DEFAULT_HALF[:4],division_profile_mm=DEFAULT_DIVISION[:4])
        seen=0
        for layer in reachable(s):
            for x in layer:
                p,_,_=step_profile(s,x.program)
                a,b=normalized_box(p,Q(149));c,d=dimensional_box(p,Q(151))
                self.assertEqual((a,b),dimensional_box(p,Q(149)))
                self.assertEqual((c,d),normalized_box(p,Q(151)))
                self.assertTrue(0<=c-a<=2 and 0<=d-b<=2)
                self.assertTrue(a/Q(149)<=c/Q(151)<=d/Q(151)<=b/Q(149))
                seen+=1
        self.assertGreater(seen,100)

    def test_mesh_refinement_and_zero_error(self):
        # A tight threshold must never be replaced by the sampled lower bound.
        w=self.report["program"]
        r=evaluate(self.c,self.s.data(),3,w)
        self.assertLessEqual(Q(r["fraction_lower_mm"]),Q(self.report["fraction_lower_mm"]))
        self.assertLessEqual(Q(self.report["fraction_gap_mm"]),Q(r["fraction_gap_mm"]))
        zero=replace(self.s,count_budget=0,paper_budget=0,half_profile_mm=(),division_profile_mm=(),target=Q(1),tolerance_mm=Q(0))
        c=select(zero);r=evaluate(c,zero.data(),3)
        self.assertEqual(r["fraction_lower_mm"],"0");self.assertEqual(r["fraction_upper_mm"],"0")
        self.assertEqual(r["fixed_distance_worst_mm"],"1")
        with self.assertRaises(ValueError):
            evaluate(self.c,self.s.data(),9)
        with self.assertRaises(ValueError):
            evaluate(self.c,self.s.data(),1,["flip","half"])

    def test_report_omission_substitution(self):
        mutations=[
            lambda r:r["width_samples"].pop(128),
            lambda r:r.update(fixed_distance_worst_mm="0"),
            lambda r:r.update(fraction_upper_mm=r["fraction_lower_mm"]),
            lambda r:r["profile"][3].update(residual_mm="0"),
            lambda r:r.update(parent_certificate_sha256="0"*64),
            lambda r:r.update(fraction_attainer_width_mm="150"),
        ]
        for mutate in mutations:
            r=deepcopy(self.report);mutate(r)
            with self.assertRaises(ValueError):verify(r,self.c,self.s.data(),depth=8)
        alt=evaluate(self.c,self.s.data(),8,["half","half","far"])
        with self.assertRaises(ValueError):verify(alt,self.c,self.s.data(),depth=8)
        coarser=evaluate(self.c,self.s.data(),2)
        with self.assertRaises(ValueError):verify(coarser,self.c,self.s.data(),depth=8)
        alt_s=replace(self.s,tolerance_mm=Q(1))
        alt_c=select(alt_s);alt_r=evaluate(alt_c,alt_s.data(),8)
        with self.assertRaises(ValueError):verify(alt_r,alt_c,self.s.data(),depth=8)

    def test_inventory_complete(self):
        root=Path(__file__).resolve().parents[2]
        ts=[t for mod in ("CalibrationWidth","CalibrationWidthSpecial") for t in re.findall(r'^theorem (\S+)',(root/(f"FujimotoOrigami/{mod}.lean")).read_text(),re.M)]
        audit=re.findall(r'^#print axioms (\S+)$',Path(__file__).with_name("calibration_width_axioms.lean").read_text(),re.M)
        self.assertEqual(len(audit),len(set(audit)))
        geometry=re.findall(r'^theorem (\S+)',(root/"FujimotoOrigami/CalibrationGeometry.lean").read_text(),re.M)
        self.assertEqual(set(audit),{"Fujimoto.Calibration.Width."+t for t in ts}|
                         {"Fujimoto.Calibration.Geometry."+t for t in geometry})

if __name__=="__main__":unittest.main(verbosity=2)
