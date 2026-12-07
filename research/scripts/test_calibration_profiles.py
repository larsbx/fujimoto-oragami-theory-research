#!/usr/bin/env python3
"""Independent checks of nonuniform profiles, width targets and physical observation boundaries."""
from copy import deepcopy
from dataclasses import replace
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import re
import unittest

from calibration_profiles import ProfileSettings,select,row,replay,comparison,DEFAULT_HALF,DEFAULT_DIVISION
from calibration_selector import Settings,select as v1_select,State
from check_calibration_profiles import check,f,parse_settings,reconstruct
from calibration_observations import classify,measure,width_status,evaluate

class ProfileTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.s=ProfileSettings();cls.c=select(cls.s)

    def test_independent_frontier(self):
        self.assertEqual(check(self.c),(14,8524));r=self.c["selected"]
        self.assertEqual(r["program"],["half","half","far","half","half","flip"])
        self.assertEqual(r["total_bound_mm"],"11747347/55457800")
        self.assertEqual((r["paid_count"],r["paper_cost"]),(5,7))
        self.assertTrue(r["ideal_guaranteed_exact"])

    def test_v1_uniform_degenerate_width_compatibility(self):
        v1=v1_select(Settings(count_budget=8))
        c=select(replace(self.s,length_lo_mm=Q(150),length_hi_mm=Q(150),tolerance_mm=Q(".50"),
                         half_profile_mm=(Q(".10"),)*8,division_profile_mm=(Q(".30"),)*8));check(c)
        self.assertEqual(c["states_by_paid_level"],v1["states_by_paid_level"])
        v1o={(r["paper_cost"],r["paid_count"],r["ideal_error_mm"],r["model_error_mm"],r["total_bound_mm"]) for r in v1["pareto"]}
        v2o={(r["paper_cost"],r["paid_count"],r["ideal_bound_mm"],r["model_bound_mm"],r["total_bound_mm"]) for r in c["pareto"]}
        self.assertEqual(v1o,v2o);self.assertEqual(c["selected"]["program"],v1["selected"]["program"])

    def test_width_target_distinction(self):
        c=select(replace(self.s,target_kind="nominal_distance"));check(c)
        self.assertIsNone(c["selected"]);self.assertEqual(c["ideal_width_floor_mm"],"4/5")
        for r in c["pareto"]:self.assertGreaterEqual(Q(r["ideal_bound_mm"]),Q("0.8"))
        self.assertEqual(max(abs(Q(149)*Q(4,5)-120),abs(Q(151)*Q(4,5)-120)),Q("0.8"))
        c=select(replace(self.s,target_kind="nominal_distance",tolerance_mm=Q("1.02")));check(c)
        self.assertEqual(c["selected"]["program"],["half","half","far","half","half","flip"])
        self.assertFalse(c["selected"]["ideal_guaranteed_exact"])

    def test_exact_threshold(self):
        E=Q(self.c["selected"]["total_bound_mm"]);w=tuple(self.c["selected"]["program"])
        for t,ok in [(E-Q(1,10**7),False),(E,True),(E+Q(1,10**7),True)]:
            s=replace(self.s,tolerance_mm=t);self.assertEqual(row(replay(w,s)[-1],s)["accepted"],ok)

    def test_flip_does_not_consume_budget(self):
        s=replace(self.s,count_budget=2,half_profile_mm=(Q(".10"),Q(".20")),division_profile_mm=(Q(".30"),Q(".40")))
        r=row(replay(("half","flip","half","flip"),s)[-1],s)
        self.assertEqual([x["residual_mm"] for x in r["trace"][1:]],["1/10","0","1/5","0"])
        self.assertEqual(r["paid_count"],2)

    def test_domain_and_profile_controls(self):
        self.assertIsNone(State().advance("flip",self.s).advance("half",self.s))
        for changes in ({"length_lo_mm":Q(0)},{"length_hi_mm":Q(148)},{"nominal_length_mm":Q(152)},
                        {"target_kind":"ambiguous"},{"half_profile_mm":(Q(0),)},
                        {"division_profile_mm":(Q(-1),)*8},{"count_budget":9},{"half_cost":0}):
            with self.assertRaises(ValueError):replace(self.s,**changes)
        zero=replace(self.s,count_budget=0,half_profile_mm=(),division_profile_mm=(),target=Q(1),paper_budget=0,tolerance_mm=Q(0))
        c=select(zero);check(c);self.assertEqual(c["selected"]["program"],[])
        c=select(replace(zero,target=Q(0)));check(c);self.assertEqual(c["selected"]["program"],["flip"])

    def test_endpoint_attainment_and_width_sample_corners(self):
        w=self.c["selected"]["program"];lo,hi=map(Q,self.c["selected"]["interval"])
        bound=Q(self.c["selected"]["total_bound_mm"])
        for L in (Q(149),Q(150),Q(151)):
            actuals=[]
            for signs in product((-1,1),repeat=5):
                x=Q(1);n=0
                for op in w:
                    x=f(op,x)
                    if op!="flip":
                        x+=signs[n]*self.s.allowance_mm(op,n)/L;n+=1
                    self.assertTrue(0<=x<=1)
                actuals.append(x);self.assertLessEqual(abs(L*(x-self.s.target)),bound)
            if L==149:self.assertEqual((min(actuals),max(actuals)),(lo,hi))

    def test_all_signed_heterogeneous_matched_corners(self):
        eb=list(map(Q,(".10",".12",".08",".14")))*3;em=list(map(Q,(".09",".11",".08")))*4
        L=Q(151);r=comparison(Q(1),L,eb,em)
        for method,budgets in (("binary",eb),("midpoint",em)):
            outcomes=[]
            for signs in product((-1,1),repeat=12):
                e=iter(a*b for a,b in zip(budgets,signs));y=L
                if method=="binary":
                    for edge in [0,0,L,L]*3:
                        y=(y+edge)/2+next(e);self.assertTrue(0<=y<=L)
                else:
                    for _ in range(4):
                        a=y/2+next(e);b=(a+y)/2+next(e);y=(L+b)/2+next(e)
                        self.assertTrue(all(0<=x<=L for x in (a,b,y)))
                outcomes.append(y)
            self.assertEqual((min(outcomes),max(outcomes)),tuple(map(Q,r[method]["interval_mm"])))
            self.assertEqual(max(abs(x-Q(4,5)*L) for x in outcomes),Q(r[method]["total_bound_mm"]))
        self.assertEqual(Q(r["binary"]["total_bound_mm"]),Q(6263,25600))
        self.assertEqual(Q(r["midpoint"]["total_bound_mm"]),Q(172899,204800))
        a=comparison(Q(1),Q(150),[Q(".50")]*12,[Q(".10")]*12)
        self.assertGreater(Q(a["binary"]["total_bound_mm"]),Q(a["midpoint"]["total_bound_mm"]))
        self.assertFalse(comparison(Q(0),Q(150),[Q(".1")]*12,[Q(".1")]*12)["binary"]["legal_all_prefixes"])
        with self.assertRaises(ValueError):comparison(Q(1),L,eb,em[:-1])

    def test_literal_short_enumeration(self):
        s=replace(self.s,count_budget=3,half_profile_mm=DEFAULT_HALF[:3],division_profile_mm=DEFAULT_DIVISION[:3],paper_budget=6)
        counts,frontier=reconstruct(parse_settings(s.data()));seen=[set() for _ in range(4)]
        def visit(x,depth):
            seen[x.count].add((x.ideal,x.lo,x.hi,x.paper))
            if depth==7:return
            for op in ("near","far","half","flip"):
                y=x.advance(op,s)
                if y is not None:visit(y,depth+1)
        visit(State(),0)
        self.assertEqual(counts,list(map(len,seen)))
        self.assertEqual(len(frontier),len(select(s)["pareto"]))

    def test_mutated_certificate_refusal(self):
        mutants=[
            lambda c:c.update(source_base="0"*40),lambda c:c["settings"].update(target_kind="nominal_distance"),
            lambda c:c["settings"].update(length_lo_mm="150"),lambda c:c["settings"]["half_profile_mm"].__setitem__(3,"0"),
            lambda c:c["settings"]["division_profile_mm"].pop(),lambda c:c["pareto"][2]["trace"][1].update(residual_mm="0"),
            lambda c:c["pareto"][3].update(total_bound_mm="0"),lambda c:c["pareto"][4]["trace"].pop(),
            lambda c:c["pareto"].pop(),lambda c:c["pareto"].append(deepcopy(c["pareto"][0])),
            lambda c:c["states_by_paid_level"].__setitem__(3,0),lambda c:c.update(ideal_width_floor_mm="3/4"),
            lambda c:c.update(selected=None),lambda c:c["ideal_count_oracle"].update(nominal_fraction_minimum_paid_count=1)]
        for mutation in mutants:
            c=deepcopy(self.c);mutation(c)
            with self.assertRaises(ValueError):check(c)

    def test_measurement_classes(self):
        self.assertEqual(classify(Q(".20"),Q(".05"),Q(".25"))[2],"within")
        self.assertEqual(classify(Q(".30"),Q(".05"),Q(".25"))[2],"inconclusive")
        self.assertEqual(classify(Q(".301"),Q(".05"),Q(".25"))[2],"outside")
        self.assertEqual(classify(Q(0),Q(".05"),Q(0))[2],"inconclusive")
        self.assertEqual(width_status(Q("149.1"),Q(".1"),Q(149),Q(151)),"contained")
        self.assertEqual(width_status(Q(149),Q(".1"),Q(149),Q(151)),"inconclusive")
        self.assertEqual(width_status(Q(148),Q(".1"),Q(149),Q(151)),"outside")
        m=measure(Q("120.15"),Q(150),Q(4,5),Q(".02"),Q(".10"),Q(".25"))
        self.assertEqual((m["signed_error_mm"],m["error_uncertainty_mm"],m["tolerance_decision"]),("3/20","1/10","within"))
        self.assertEqual(measure(Q("120.15"),Q(150),Q(4,5),Q(".02"),Q(".10"),Q(".25"),"nominal_distance",Q(150))["error_uncertainty_mm"],"1/50")
        plan=dict(arms={"X7":dict(target_fraction="4/5",read_end="A",predicted_bound_mm="1/4")},
                  length_lo_mm="149",length_hi_mm="151",tolerance_mm="1/4")
        r=dict(plan_sha256="hash",method="X7",target_fraction="4/5",read_end="A",status="")
        self.assertEqual(evaluate(plan,"hash",r)["tolerance_decision"],"missing")
        with self.assertRaises(ValueError):evaluate(plan,"wrong",r)

    def test_inventory_complete(self):
        root=Path(__file__).resolve().parents[2];declared=set()
        for mod in ("CalibrationProfiles","CalibrationBudget"):
            ns=[]
            for line in (root/"FujimotoOrigami"/(mod+".lean")).read_text().splitlines():
                m=re.fullmatch(r"namespace (\S+)",line);e=re.fullmatch(r"end (\S+)",line);t=re.match(r"theorem (\S+)",line)
                if m:ns.append(m[1])
                elif e and ns and ns[-1]==e[1]:ns.pop()
                elif t:declared.add(".".join(ns+[t[1]]))
        audited=re.findall(r"^#print axioms (\S+)$",Path(__file__).with_name("calibration_profiles_axioms.lean").read_text(),re.M)
        self.assertEqual(len(audited),len(set(audited)));self.assertEqual(set(audited),declared)

if __name__=="__main__":unittest.main(verbosity=2)
