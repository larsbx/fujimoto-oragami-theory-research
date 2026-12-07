#!/usr/bin/env python3
"""Independent reproducible controls, including adverse errors and substitutions."""
from copy import deepcopy
from dataclasses import replace
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import math
import re
import unittest
from calibration_selector import Settings, State, reachable, replay, row, select, fifths_comparison
from check_calibration_certificate import check, f, settings, transition, objective, full_frontier
from mixed_cost_check import minimum_program, cost, chain_cost, apply_operation, operation_cost

class CalibrationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.s=Settings();cls.cert=select(cls.s)

    def test_ideal_inverse_witness(self):
        for b in range(1,33):
            for a in range(b+1):
                if math.gcd(a,b)!=1:continue
                w=minimum_program(a,b);x=Q(1)
                for op in w:
                    v=apply_operation(op,x);x=f(op,x);self.assertEqual(x,v)
                self.assertEqual(x,Q(a,b));self.assertEqual(sum(operation_cost(op) for op in w),cost(a,b))
        for q in range(1,257):self.assertEqual(cost(1,q),chain_cost(q))

    def test_endpoints_zero_budget(self):
        for t,w in [(Q(0),['flip']),(Q(1),[])]:
            c=select(replace(self.s,target=t,tolerance_mm=Q(0),count_budget=0,paper_budget=0));check(c)
            self.assertEqual(c['selected']['program'],w);self.assertEqual(c['selected']['total_bound'],'0')
        c=select(replace(self.s,count_budget=0,paper_budget=0));check(c);self.assertIsNone(c['selected'])

    def test_default_selection(self):
        self.assertEqual(check(self.cert),(12,3788));r=self.cert['selected']
        self.assertEqual(r['program'],['half','half','far']);self.assertEqual((r['paid_count'],r['paper_cost']),(3,5))
        self.assertEqual(r['ideal'],'4/5');self.assertEqual(Q(r['total_bound_mm']),Q(4947,12490))

    def test_tighter_selection(self):
        c=select(replace(self.s,count_budget=8,tolerance_mm=Q(35,100)));self.assertEqual(check(c),(14,8524));r=c['selected']
        self.assertEqual(r['program'],['half','half','far','half','half','flip']);self.assertEqual((r['paid_count'],r['paper_cost']),(5,7))
        self.assertEqual(r['ideal'],'4/5');self.assertEqual(Q(r['total_bound_mm']),Q(12441,49960))
        self.assertEqual(Q(r['total_bound_mm']),Q(self.cert['selected']['total_bound_mm'])/4+Q(3,20))
        c=select(replace(self.s,count_budget=8,tolerance_mm=Q(1,10)));check(c);self.assertIsNone(c['selected'])
        c=select(replace(self.s,half_error_mm=Q(0),division_error_mm=Q(0),tolerance_mm=Q(0),count_budget=3,paper_budget=5));check(c);self.assertTrue(c['selected']['exact_ideal'])

    def test_threshold(self):
        E=Q(self.cert['selected']['total_bound_mm']);w=('half','half','far')
        for t,ok in [(E-Q(1,100000),False),(E,True),(E+Q(1,100000),True)]:
            s=replace(self.s,tolerance_mm=t);self.assertEqual(row(replay(w,s)[-1],s)['accepted'],ok)

    def test_domain_refusal(self):
        self.assertIsNone(State().advance('flip',self.s).advance('half',self.s))
        self.assertEqual(replay(('flip','half'),replace(self.s,half_error_mm=Q(0)))[-1].ideal,0)
        with self.assertRaises(ValueError):replay(('flip','half','flip'),self.s)
        for kwargs in [{'half_error_mm':Q(-1)},{'length_mm':Q(0)},{'target':Q(5,4)},{'tolerance_mm':Q(-1)},{'count_budget':9},{'division_cost':0}]:
            with self.assertRaises(ValueError):replace(self.s,**kwargs)
        self.assertGreater(abs(1/(1+Q(-1,2))-1),Q(1,2))

    def test_distinct_histories(self):
        layer=list(reachable(replace(self.s,count_budget=1)))[1]
        self.assertEqual(len({(r.lo,r.hi,r.paper) for r in layer if r.ideal==Q(1,2)}),2)

    def test_literal_enumeration(self):
        s=settings(replace(self.s,count_budget=3,paper_budget=6).data());levels=[set() for _ in range(4)]
        def visit(state,n,depth):
            levels[n].add(state)
            if depth==8:return
            for op in ('half','near','far','flip'):
                k=n+(op!='flip')
                if k<=3:
                    r=transition(state,op,s)
                    if r is not None:visit(r,k,depth+1)
        visit((Q(1),Q(1),Q(1),0),0,0);counts,frontier=full_frontier(s)
        self.assertEqual(counts,[len(l) for l in levels]);os={objective(x,n,s) for n,l in enumerate(levels) for x in l}
        self.assertEqual(frontier,{a for a in os if not any(b!=a and all(x<=y for x,y in zip(b,a)) for b in os)})

    def test_variable_gain(self):
        a=[Q(1,2),Q(3,8),Q(1),Q(0),Q(2,3)];b=[Q(1,99),Q(1,100),Q(0),Q(3,20),Q(1,15)];E=Q(1,10)
        for n in range(6):
            e=E
            for r,d in zip(a[:n],b[:n]):e=r*e+d
            self.assertEqual(e,E*math.prod(a[:n])+sum(b[j]*math.prod(a[j+1:n]) for j in range(n)))

    def test_all_signed_12_fold_corners(self):
        L,eps,t=Q(150),Q(1,10),Q(4,5);c=fifths_comparison(L,eps);eta=eps/L
        for method in ('binary','midpoint'):
            values=[]
            for signs in product((-1,1),repeat=12):
                d=iter(e*eta for e in signs);y=Q(1)
                if method=='binary':
                    for bit in [0,0,1,1]*3:y=(y+bit)/2+next(d);self.assertTrue(0<=y<=1)
                else:
                    for _ in range(4):
                        a=y/2+next(d);b=(a+y)/2+next(d);y=(1+b)/2+next(d)
                        self.assertTrue(all(0<=x<=1 for x in (a,b,y)))
                values.append(y)
            self.assertEqual(max(abs(y-t)*L for y in values),Q(c[method]['total_bound_mm']))
            self.assertEqual((max(values)-min(values))*L/2,Q(c[method]['model_error_mm']))
        self.assertEqual(fifths_comparison(L,eps,budget=11)['binary']['unused_folds'],3)

    def test_nonlinear_extrema(self):
        w=['half','half','far'];vs=[]
        for signs in product((-1,1),repeat=3):
            x=Q(1)
            for op,e in zip(w,signs):x=f(op,x)+e*self.s.allowance(op);self.assertTrue(0<=x<=1)
            vs.append(x)
        self.assertEqual([str(min(vs)),str(max(vs))],self.cert['selected']['interval'])

    def test_certificate_substitutions(self):
        mutants=[lambda c:c.update(source_base='0'*40),lambda c:c['settings'].update(division_error_mm='0'),
          lambda c:c['settings'].update(half_cost=0),lambda c:c['pareto'][1]['trace'].pop(1),
          lambda c:c['pareto'][1]['program'].reverse(),lambda c:c['pareto'][2].update(total_bound='0'),
          lambda c:c['pareto'][0].update(paper_cost=1),lambda c:c['pareto'].pop(),
          lambda c:c['pareto'].append(deepcopy(c['pareto'][0])),lambda c:c['states_by_paid_level'].__setitem__(3,0),
          lambda c:c.update(selected=None),lambda c:c['ideal_count_oracle'].update(ideal_only_minimum_paid_count=1)]
        for fn in mutants:
            c=deepcopy(self.cert);fn(c)
            with self.assertRaises(ValueError):check(c)

    def test_inventory_complete(self):
        root=Path(__file__).resolve().parents[2];declared=set()
        for mod in ('ManufacturingCalibration','ReferenceMarks'):
            ns=[]
            for line in (root/'FujimotoOrigami'/(mod+'.lean')).read_text().splitlines():
                m=re.fullmatch(r'namespace (\S+)',line);e=re.fullmatch(r'end (\S+)',line);t=re.match(r'theorem (\S+)',line)
                if m:ns.append(m[1])
                elif e and ns and ns[-1]==e[1]:ns.pop()
                elif t:declared.add('.'.join(ns+[t[1]]))
        audited=re.findall(r'^#print axioms (\S+)$',Path(__file__).with_name('calibration_axioms.lean').read_text(),re.M)
        self.assertEqual(len(audited),len(set(audited)));self.assertEqual(set(audited),declared)

if __name__=='__main__':unittest.main(verbosity=2)
