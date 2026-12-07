#!/usr/bin/env python3
"""Exact bounded reference-mark Pareto selection in the source mixed grammar.
No clipping; exact endpoints and zero-error read-end changes; epsilon for a whole
division is independent of its charged paper-fold count. At most 8 paid steps.
"""
from __future__ import annotations
import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
import json
from pathlib import Path
from mixed_cost_check import PAID_OPS, apply_operation, operation_cost, minimum_program, cost

SCHEMA = "fujimoto-reference-calibration/v1"
SOURCE = "c9316a4bb7dc2941b71413ac5d5b50207bf2491b"
MODEL = "Fujimoto.Calibration.ReferenceMarks/v1"
ORDER = "paper, count, total_bound, ideal_error, model_error, witness"

@dataclass(frozen=True)
class Settings:
    target: Q = Q(4, 5)
    length_mm: Q = Q(150)
    tolerance_mm: Q = Q(1, 2)
    half_error_mm: Q = Q(1, 10)
    division_error_mm: Q = Q(3, 10)
    count_budget: int = 7
    paper_budget: int = 12
    division_cost: int = 3
    half_cost: int = 1

    def __post_init__(self):
        if not 0 <= self.target <= 1 or self.length_mm <= 0:
            raise ValueError("invalid target or length")
        if min(self.tolerance_mm, self.half_error_mm, self.division_error_mm) < 0:
            raise ValueError("negative allowance")
        if not 0 <= self.count_budget <= 8 or not 0 <= self.paper_budget <= 24:
            raise ValueError("count cap 8, paper cap 24")
        if not 1 <= self.division_cost <= 24 or not 1 <= self.half_cost <= 24:
            raise ValueError("positive paid weights required")

    def allowance(self, op, paid_before=0):
        return (Q(0) if op == 'flip' else self.half_error_mm if op == 'half' else self.division_error_mm) / self.length_mm

    @property
    def tol(self): return self.tolerance_mm / self.length_mm

    def data(self): return {k: str(v) if isinstance(v, Q) else v for k, v in vars(self).items()}

@dataclass(frozen=True)
class State:
    ideal: Q = Q(1)
    lo: Q = Q(1)
    hi: Q = Q(1)
    count: int = 0
    paper: int = 0
    program: tuple = ()

    def key(self): return self.ideal, self.lo, self.hi, self.count, self.paper

    def advance(self, op, s):
        count = self.count + operation_cost(op)
        paper = self.paper + operation_cost(op, s.division_cost, s.half_cost)
        if count > s.count_budget or paper > s.paper_budget: return None
        left, right = (self.hi, self.lo) if op in ('far', 'flip') else (self.lo, self.hi)
        err = s.allowance(op, self.count)
        lo, hi = apply_operation(op, left) - err, apply_operation(op, right) + err
        if not 0 <= lo <= hi <= 1: return None
        ideal = apply_operation(op, self.ideal)
        assert lo <= ideal <= hi
        return State(ideal, lo, hi, count, paper, self.program + (op,))

    def objective(self, s):
        return self.paper, self.count, abs(self.ideal-s.target), max(self.ideal-self.lo,self.hi-self.ideal), max(s.target-self.lo,self.hi-s.target)


def replay(program, s):
    states = [State()]
    for op in program:
        nxt = states[-1].advance(op, s)
        if nxt is None: raise ValueError('illegal prefix or budget')
        states.append(nxt)
    return states


def reachable(s):
    """Complete paid-depth state enumeration, not nominal-value pruning.
    Repeated free flips cancel, so one optional flip per gap is exhaustive.
    """
    start = State(); mirror = start.advance('flip', s)
    layer = {x.key(): x for x in (start, mirror)}
    for n in range(s.count_budget+1):
        yield tuple(layer.values())
        if n == s.count_budget: break
        nxt = {}
        for x in layer.values():
            for op in PAID_OPS:
                y = x.advance(op, s)
                if y is None: continue
                for z in (y, y.advance('flip', s)):
                    old = nxt.get(z.key())
                    if old is None or (len(z.program),z.program) < (len(old.program),old.program): nxt[z.key()] = z
        layer = nxt


def dominates(a,b): return a != b and all(x <= y for x,y in zip(a,b))
def rank(x,s):
    p,c,b,e,t = x.objective(s)
    return p,c,t,b,e,len(x.program),x.program

def snapshot(x): return dict(ideal=str(x.ideal),interval=[str(x.lo),str(x.hi)],paid_count=x.count,paper_cost=x.paper)
def row(x,s):
    p,c,b,e,t=x.objective(s)
    return dict(program=list(x.program),**snapshot(x),ideal_error=str(b),model_error=str(e),total_bound=str(t),
        ideal_error_mm=str(b*s.length_mm),model_error_mm=str(e*s.length_mm),total_bound_mm=str(t*s.length_mm),
        exact_ideal=b==0,accepted=t<=s.tol,trace=[snapshot(i) for i in replay(x.program,s)])


def select(s):
    frontier={};counts=[]
    for layer in reachable(s):
        counts.append(len(layer))
        for x in layer:
            o=x.objective(s)
            if o in frontier:
                if rank(x,s)<rank(frontier[o],s): frontier[o]=x
                continue
            if any(dominates(k,o) for k in frontier): continue
            for k in [k for k in frontier if dominates(o,k)]: del frontier[k]
            frontier[o]=x
    rows=[row(x,s) for x in sorted(frontier.values(),key=lambda x:rank(x,s))]
    selected=next((r for r in rows if r['accepted']),None)
    oracle=None
    if s.target.denominator<=4096:
        w=minimum_program(s.target.numerator,s.target.denominator)
        n=cost(s.target.numerator,s.target.denominator)
        v=Q(1)
        for op in w: v=apply_operation(op,v)
        assert v==s.target and sum(operation_cost(op) for op in w)==n
        oracle={'ideal_only_minimum_paid_count':n,'program':list(w)}
    return dict(schema=SCHEMA,source_base=SOURCE,model=MODEL,settings=s.data(),selection_order=ORDER,
        states_by_paid_level=counts,ideal_count_oracle=oracle,pareto=rows,selected=selected,
        status='within_model_tolerance' if selected else 'no_witness_within_declared_budgets')


def fifths_comparison(length_mm, crease_error_mm, start=Q(1), budget=12):
    if length_mm<=0 or crease_error_mm<0 or not 0<=start<=1 or budget<0: raise ValueError('invalid benchmark')
    result={};target=Q(4,5)
    for key,c,rho,inj in [('binary',4,Q(1,16),Q(15,8)),('midpoint',3,Q(3,8),Q(7,4))]:
        n,unused=divmod(budget,c); gain=rho**n
        b=gain*abs(start-target)*length_mm; noise=inj*crease_error_mm*(1-gain)/(1-rho)
        result[key]=dict(rounds=n,folds_spent=n*c,unused_folds=unused,ideal_mark=str(target+gain*(start-target)),
            ideal_error_mm=str(b),model_error_mm=str(noise),total_bound_mm=str(b+noise),fixed_point_gain=str(gain))
    return result


def lean_q(x):
    x=Q(x);return f'({x.numerator} / {x.denominator} : ℚ)'

def lean_w(w): return '['+', '.join('Op.'+op for op in w)+']'

def lean_witness(cert):
    """Kernel-checked normalization and real trajectory theorems, not native_decide."""
    s=cert['settings'];eh=lean_q(Q(s['half_error_mm'])/Q(s['length_mm']));ed=lean_q(Q(s['division_error_mm'])/Q(s['length_mm']))
    tgt=lean_q(s['target']);tol=lean_q(Q(s['tolerance_mm'])/Q(s['length_mm']))
    lines=['import FujimotoOrigami.ReferenceMarks','','open Fujimoto.Calibration','set_option maxHeartbeats 3000000',f'-- Base {SOURCE}']
    for i,r in enumerate(cert['pareto']):
        w=lean_w(r['program']);box=f"(⟨{lean_q(r['interval'][0])}, {lean_q(r['interval'][1])}⟩ : Interval ℚ)"
        proof='norm_num [Interval.checked, Interval.Valid, Interval.step, Op.eval]';worst='norm_num [Interval.worst, max_def]'
        lines += ['',f'-- Witness {i+1}',f"example : evalProgram {w} (1 : ℚ) = {lean_q(r['ideal'])} := by norm_num [evalProgram, Op.eval]",
          f"example : programCharge 1 1 {w} = {r['paid_count']} := by decide",
          f"example : programCharge {s['division_cost']} {s['half_cost']} {w} = {r['paper_cost']} := by decide",
          f'example : Interval.checked {eh} {ed} {w} ⟨1,1⟩ = some {box} := by {proof}',
          f"example : |evalProgram {w} (1 : ℚ) - {tgt}| = {lean_q(r['ideal_error'])} := by norm_num [evalProgram, Op.eval]",
          f"example : Interval.worst {box} {lean_q(r['ideal'])} = {lean_q(r['model_error'])} := by {worst}",
          f"example : Interval.worst {box} {tgt} = {lean_q(r['total_bound'])} := by {worst}",
          f"example : programCharge 1 1 {w} ≤ {s['count_budget']} ∧ programCharge {s['division_cost']} {s['half_cost']} {w} ≤ {s['paper_budget']} := by decide",
          f"example : {'¬ ' if not r['accepted'] else ''}(Interval.worst {box} {tgt} ≤ {tol}) := by {worst}"]
        if r['accepted']:
            lines += [f'example (actual : ℝ) (hr : Interval.Runs (↑{eh} : ℝ) (↑{ed} : ℝ) {w} 1 actual) :',
              f'    |actual - (↑{tgt} : ℝ)| ≤ (↑{tol} : ℝ) := by',
              f'  exact Interval.rational_certificate_real (w := {w}) (εh := {eh}) (εd := {ed})',
              f'    (target := {tgt}) (tol := {tol}) (J := {box})',f'    (by norm_num) (by norm_num) (by {proof}) (by {worst}) hr']
    return '\n'.join(lines)+'\n'


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k,v in vars(Settings()).items(): p.add_argument('--'+k.replace('_','-'), type=Q if isinstance(v,Q) else int, default=v)
    p.add_argument('--output',type=Path);p.add_argument('--lean-output',type=Path)
    a=p.parse_args()
    try: data=select(Settings(**{k:v for k,v in vars(a).items() if k not in ('output','lean_output')}))
    except ValueError as e: p.error(str(e))
    body=json.dumps(data,indent=2,sort_keys=True)+'\n'
    if a.output:a.output.write_text(body)
    else:print(body,end='')
    if a.lean_output:a.lean_output.write_text(lean_witness(data))

if __name__=='__main__':main()
