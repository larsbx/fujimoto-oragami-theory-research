import copy
from dataclasses import replace
from fractions import Fraction as Q
from random import Random
import unittest

from calibration_width_refinement import (
    BROAD, QUERIES, State, objectives, produce, refined_fraction, subdivided_sign,
    safe_cover, verify_report, weak,
)
from calibration_width_refinement_export import source
from check_calibration_width_refinement import independent
from test_calibration_width_optimizer import small, run


class WidthRefinementTests(unittest.TestCase):
    def test_same_word_adaptive_exact_certificate(self):
        s=BROAD
        x=run(s,("half","far","far","near"))
        m=Q(1753551,7042760)
        self.assertEqual(refined_fraction(x,s,s.target,0),(m,Q(132052573233,56342080)))
        self.assertFalse(subdivided_sign(x,s.target,m,0,s.length_lo_mm,s.length_hi_mm))
        self.assertTrue(subdivided_sign(x,s.target,m,1,s.length_lo_mm,s.length_hi_mm))
        self.assertEqual(refined_fraction(x,s,s.target,1),(m,m))
        self.assertEqual(refined_fraction(x,s,s.target,2),(m,m))
        self.assertEqual(objectives(x,s,0)[0],objectives(x,s,1)[0])

    def test_nonfront_unresolved_does_not_disqualify_exact_pareto(self):
        r0,*_=produce(BROAD,0)
        r1,*_=produce(BROAD,1)
        self.assertEqual(r0["states_by_paid_level"],[2,2,8,18,48])
        self.assertEqual(r0["unresolved_state_count"],2)
        self.assertEqual(r0["acceptance_counts"],dict(accepted=2,refused=75,unresolved=1))
        self.assertEqual(r1["unresolved_state_count"],0)
        self.assertEqual(r1["acceptance_counts"],dict(accepted=3,refused=75,unresolved=0))
        self.assertTrue(r0["exact_frontier"] and r1["exact_frontier"])
        self.assertEqual(r0["outer_frontier"],r1["outer_frontier"])
        self.assertEqual(len(r0["outer_frontier"]),4)
        self.assertEqual(r0["selected"],r1["selected"])
        self.assertEqual(r0["decision"],"chosen")

    def test_unresolved_then_chosen_charge_variant(self):
        s=QUERIES["broad-cheap"]
        r0,states,vals,front,covers,c=produce(s,0)
        r1,*_=produce(s,1)
        self.assertEqual(r0["states_by_paid_level"],[2,2,8,18,50])
        self.assertFalse(r0["exact_frontier"])
        self.assertEqual(r0["unresolved_state_count"],4)
        self.assertEqual(r0["decision"],"unresolved")
        self.assertIsNone(r0["selected"])
        self.assertIsNotNone(r0["safe_candidate_not_optimal"])
        self.assertEqual(r1["decision"],"chosen")
        self.assertTrue(r1["exact_frontier"])
        self.assertEqual(r1["selected"]["program"],["half","far","far","near"])
        self.assertEqual(r1["selected"]["upper_objective"][-1],"1753551/7042760")
        self.assertEqual(r1["unresolved_state_count"],0)
        # Exported source proves coverage, literal enclosures and feasibility,
        # but not exactness, rejection or optimality when the gate is false.
        text=source(s,r0,states,vals,front,covers,c,16)
        self.assertIn("theorem safe_only",text)
        self.assertIn("theorem uncertain3_enclosure",text)
        self.assertNotIn("theorem selected_result",text)
        self.assertNotIn("theorem refused_result",text)
        self.assertNotIn("theorem exact_frontier",text)

    def test_decisions_without_exact_front(self):
        for case,want in [("broad-cheap-select","chosen"),("broad-cheap-refused","refused")]:
            s=QUERIES[case]
            r,*_=produce(s,0)
            self.assertFalse(r["exact_frontier"])
            self.assertEqual(r["decision"],want)
            self.assertGreater(r["unresolved_state_count"],0)
        self.assertEqual(produce(QUERIES["broad-cheap-select"],0)[0]["selected"]["program"],
                         ["far","half","flip","half"])

    def test_same_state_cover_not_endpoint_comparison(self):
        r,xs,vs,front,covers,_=produce(BROAD,0)
        x=next(x for x in xs if x.word==("half","far","far","near"))
        self.assertFalse(weak(vs[x.key()][2],vs[x.key()][0]))
        self.assertTrue(safe_cover(x,x,vs))
        extended=run(BROAD,x.word+("flip","flip"))
        self.assertEqual(x.key(),extended.key())
        self.assertFalse(safe_cover(extended,x,vs))
        self.assertTrue(safe_cover(x,extended,vs))

    def test_nested_samples_and_gap(self):
        for s in [BROAD,QUERIES["broad-cheap"],replace(BROAD,target_kind="nominal_distance")]:
            _,xs,*_=produce(s,0)
            for x in xs:
                vals=[objectives(x,s,n) for n in range(3)]
                for n,(sample,lo,hi) in enumerate(vals):
                    self.assertTrue(weak(sample,lo) and weak(lo,hi))
                    for i,t in [(3,x.base.ideal),(4,s.target)]:
                        G=t*(1-t)*(s.length_hi_mm-s.length_lo_mm)/2**n
                        self.assertLessEqual(hi[i]-lo[i],G)
                    if n:
                        p,pl,pu=vals[n-1]
                        self.assertTrue(weak(p,sample) and weak(pl,lo) and weak(hi,pu))
                    if s.target_kind=="nominal_distance":
                        self.assertEqual(sample[-1],hi[-1])
                        self.assertEqual(lo[-1],hi[-1])

    def test_exact_width_and_tolerance_tie(self):
        s=replace(small(),target=Q(1,2),length_hi_mm=Q(2),count_budget=0,paper_budget=0,
                  half_profile_mm=(),division_profile_mm=(),tolerance_mm=Q(1))
        a,*_=produce(s,0)
        b,*_=produce(replace(s,tolerance_mm=Q(999,1000)),1)
        self.assertEqual(a["states_by_paid_level"],[2])
        self.assertEqual(a["decision"],"chosen")
        self.assertEqual(a["selected"]["program"],[])
        self.assertEqual(b["decision"],"refused")
        c,*_=produce(small(),2)
        self.assertTrue(c["exact_frontier"])
        self.assertEqual(c["unresolved_state_count"],0)

    def test_report_binding_and_mutations(self):
        s=QUERIES["broad-cheap"]
        r,*_=produce(s,0)
        verify_report(r,s.data(),0)
        for edit in (
            lambda a:a["outer_frontier"].pop(),
            lambda a:a["unresolved"].pop(),
            lambda a:a.update(exact_frontier=True),
            lambda a:a.update(decision="refused"),
            lambda a:a.update(depth=1),
            lambda a:a.update(catalogue_sha256="0"*64),
            lambda a:a["outer_frontier"][0]["sampled_lower"].__setitem__(-1,"0"),
            lambda a:a["unresolved"][0]["upper_objective"].__setitem__(-1,"0"),
        ):
            c=copy.deepcopy(r);edit(c)
            with self.assertRaisesRegex(ValueError,"omission or substitution"):
                verify_report(c,s.data(),0)
        with self.assertRaisesRegex(ValueError,"omission or substitution"):
            verify_report(r,s.data(),1)
        with self.assertRaisesRegex(ValueError,"omission or substitution"):
            verify_report(r,replace(s,tolerance_mm=Q(0)).data(),0)
        with self.assertRaisesRegex(ValueError,"depth must"):
            produce(s,-1)

    def test_independent_cover_and_lower_tampering(self):
        s=QUERIES["broad-cheap"]
        r,xs,vals,front,covers,chosen=produce(s,0)
        self.assertIsNone(chosen)
        v=dict(vals);k=next(iter(v));a,b,c=v[k];v[k]=(a[:-1]+(a[-1]+1,),b,c)
        with self.assertRaisesRegex(ValueError,"objective/sample/enclosure"):
            independent(s,0,xs,v,front,covers,False,"unresolved",None)
        with self.assertRaisesRegex(ValueError,"graph/canonical"):
            independent(s,0,xs[1:],vals,front,covers,False,"unresolved",None)
        bad=dict(covers);bad[k]=len(front)
        with self.assertRaisesRegex(ValueError,"invalid cover"):
            independent(s,0,xs,vals,front,bad,False,"unresolved",None)
        with self.assertRaisesRegex(ValueError,"exact-frontier"):
            independent(s,0,xs,vals,front,covers,True,"unresolved",None)
        with self.assertRaisesRegex(ValueError,"unresolved cannot"):
            independent(s,0,xs,vals,front,covers,False,"refused",None)

    def test_seeded_small_queries(self):
        rng=Random(1214)
        for _ in range(20):
            d=rng.randint(0,3)
            lo=Q(rng.randint(1,5))
            s=replace(small(),target=Q(rng.randint(0,12),12),
                      target_kind=rng.choice(("actual_fraction","nominal_distance")),
                      length_lo_mm=lo,nominal_length_mm=lo,length_hi_mm=lo+rng.randint(0,5),
                      tolerance_mm=Q(rng.randint(0,10),10),count_budget=d,paper_budget=2*d,
                      half_profile_mm=tuple(Q(rng.randint(0,5),10) for _ in range(d)),
                      division_profile_mm=tuple(Q(rng.randint(0,5),10) for _ in range(d)))
            a,xs,vs,*_=produce(s,0);b,ys,ws,*_=produce(s,2)
            self.assertEqual(a["states_by_paid_level"],b["states_by_paid_level"])
            self.assertEqual([x.key() for x in xs],[y.key() for y in ys])
            for k in vs:
                self.assertTrue(weak(vs[k][1],ws[k][1]) and weak(ws[k][2],vs[k][2]))
            if a["exact_frontier"] and b["exact_frontier"]:
                f=lambda r: [(x["program"],x["upper_objective"]) for x in r["outer_frontier"]]
                self.assertEqual(f(a),f(b))


if __name__=="__main__":
    unittest.main()
