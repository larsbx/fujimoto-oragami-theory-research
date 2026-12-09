import copy
import unittest
from dataclasses import replace
from fractions import Fraction as Q

from calibration_profiles import ProfileSettings, objective as old_objective
from calibration_width_optimizer import (
    State, CASES, fraction_bounds, nonnegative, objectives, produce,
    reachable, row_status, sharp, verify_report,
)
from check_calibration_width_optimizer import nonnegative as other_nonnegative, reconstruct
from calibration_width_export import source


def run(s,w):
    x=State()
    for op in w:
        x=x.advance(op,s)
        if x is None:
            return None
    return x


def small():
    return ProfileSettings(target=Q(1,2),nominal_length_mm=Q(1),length_lo_mm=Q(1),
                           length_hi_mm=Q(1),tolerance_mm=Q(0),count_budget=1,
                           paper_budget=1,half_profile_mm=(Q(0),),division_profile_mm=(Q(0),),
                           division_cost=1)


def broad():
    return ProfileSettings(target=Q(3,8),nominal_length_mm=Q(20),length_lo_mm=Q(1),
                           length_hi_mm=Q(10000),tolerance_mm=Q(1,4),count_budget=4,paper_budget=10,
                           half_profile_mm=tuple(map(Q,("1/20","3/50","2/25","11/100"))),
                           division_profile_mm=tuple(map(Q,("1/5","19/100","6/25","1/10"))))


class WidthOptimizerTests(unittest.TestCase):
    def test_exact_x5_x7_and_not_old_bound(self):
        s=CASES["fraction-tight"]
        x5=run(s,("half","half","far"))
        x7=run(s,("half","half","far","half","half","flip"))
        for x,e in [(x5,Q(7371,18610)),(x7,Q(77797,372200))]:
            self.assertEqual(fraction_bounds(x,s,s.target),(e,e))
            self.assertLess(e,old_objective(x.base,s)[-1])
        o=objectives(x7,CASES["nominal-tight"])
        self.assertEqual(o[0],o[1])
        self.assertEqual(o[0][-1],Q(375557,372200))
        self.assertEqual(row_status(objectives(x7,s),s),"accepted")

    def test_symbolic_refinement_not_sample_quotient(self):
        s=small()
        a,b=run(s,("half",)),run(s,("near",))
        self.assertEqual(a.base.key(),b.base.key())
        # These happen to be extensionally equal; unreduced homogeneous
        # pairs deliberately keep them distinct. A minimal rational-function
        # quotient is not claimed.
        self.assertNotEqual(a.key(),b.key())
        self.assertEqual(a.box(Q(1)),b.box(Q(1)))
        r,states,vals,front,chosen=produce(s)
        self.assertEqual(r["states_by_paid_level"],[2,4])
        self.assertEqual(r["conservative_states_by_paid_level"],[2,3])
        self.assertEqual(r["conservative_keys_split"],1)
        self.assertEqual(chosen.word,("far",))
        self.assertEqual(len(reconstruct(s)),len(states))

    def test_same_lower_sample_different_width_functions(self):
        # Synthetic state-level substitution control, NOT a claim of
        # reachability of these two coefficient arrays.
        s=replace(small(),length_hi_mm=Q(2),count_budget=3,paper_budget=3,
                  half_profile_mm=(Q(0),)*3,division_profile_mm=(Q(0),)*3)
        from calibration_selector import State as Base
        b=Base(Q(1,2),Q(2,5),Q(3,5),2,2)
        a=State(b,((Q(1,2),Q(1)),(-Q(1,10),Q(0)),(Q(0),Q(0))),
                ((Q(1,2),Q(1)),(Q(1,10),Q(0)),(Q(0),Q(0))))
        c=State(b,((Q(1,2),Q(1)),(Q(0),Q(0)),(-Q(1,10),Q(0))),
                ((Q(1,2),Q(1)),(Q(0),Q(0)),(Q(1,10),Q(0))))
        self.assertEqual(a.box(Q(1)),c.box(Q(1)))
        self.assertNotEqual(a.box(Q(2)),c.box(Q(2)))
        y,z=a.advance("half",s),c.advance("half",s)
        self.assertEqual(y.base.key(),z.base.key())
        self.assertNotEqual(y.key(),z.key())
        self.assertNotEqual(y.box(Q(2)),z.box(Q(2)))

    def test_flip_and_illegal_prefix(self):
        s=CASES["fraction-tight"]
        x=run(s,("half","near","half"))
        self.assertEqual(x.advance("flip",s).advance("flip",s).key(),x.key())
        self.assertEqual(x.advance("flip",s).advance("flip",s).advance("half",s).key(),
                         x.advance("half",s).key())
        s=replace(small(),half_profile_mm=(Q(1),))
        self.assertIsNone(run(s,("half",)))
        self.assertIsNone(run(s,("half","flip")))

    def test_nonnegative_not_just_sample_endpoints(self):
        # (q-1)(q-2) vanishes at endpoints and is negative inside.
        p=(Q(2),Q(-3),Q(1))
        self.assertFalse(nonnegative(p,Q(1),Q(2)))
        self.assertFalse(other_nonnegative(p,Q(1),Q(2)))

    def test_rigorous_unresolved_and_no_exact_pareto_claim(self):
        s=broad()
        x=run(s,("half","far","far","near"))
        lo,hi=objectives(x,s)
        self.assertEqual(lo[-1],Q(1753551,7042760))
        self.assertEqual(hi[-1],Q(132052573233,56342080))
        self.assertLess(lo[-1],s.tolerance_mm)
        self.assertGreater(hi[-1],s.tolerance_mm)
        self.assertFalse(sharp(x,s,s.target,lo[-1]))
        r,states,vals,front,chosen=produce(s)
        self.assertGreater(r["unresolved_state_count"],0)
        self.assertIsNone(front)
        self.assertIsNone(r["pareto"])
        self.assertEqual(r["status"],"unresolved_exact_ranking")
        with self.assertRaisesRegex(ValueError,"not an exact catalogue"):
            source(s,r,states,vals,(),None,8)

    def test_refuse_report_substitutions(self):
        s=small();r,*_=produce(s)
        verify_report(r,s.data())
        for edit in (
            lambda q: q["pareto"].pop(),
            lambda q: q.update(catalogue_sha256="0"*64),
            lambda q: q.update(states_by_paid_level=[2,3]),
            lambda q: q["selected"]["low_coefficients"][0].__setitem__(0,"0"),
            lambda q: q["pareto"][0]["upper_objective"].__setitem__(-1,"0"),
        ):
            c=copy.deepcopy(r);edit(c)
            with self.assertRaisesRegex(ValueError,"omission or substitution"):
                verify_report(c,s.data())
        # A coherent different query is not acceptable merely because it is a
        # self-consistent freshly computed report.
        other,*_=produce(replace(s,target=Q(1)))
        with self.assertRaisesRegex(ValueError,"omission or substitution"):
            verify_report(other,s.data())

    def test_zero_budget_closes_free_read_ends(self):
        s=replace(small(),target=Q(1),count_budget=0,paper_budget=0,half_profile_mm=(),division_profile_mm=())
        r,*_=produce(s)
        self.assertEqual(r["states_by_paid_level"],[2])
        self.assertEqual(r["selected"]["program"],[])
        self.assertEqual(run(s,("flip","flip","flip")).key(),run(s,("flip",)).key())


if __name__=="__main__":
    unittest.main()
