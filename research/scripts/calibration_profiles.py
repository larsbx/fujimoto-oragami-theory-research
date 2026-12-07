#!/usr/bin/env python3
"""Exact nonuniform residual selector with a fixed but uncertain strip length.

Residuals in mm are normalized at the lower length bound. Profile entries are
indexed by preceding paid steps, not operations including free flips. The
result is a sufficient certificate, not exact physical optimality for a
nondegenerate length band. Reuse the v1 source grammar and state enumeration.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
import json
from pathlib import Path

from calibration_selector import reachable, replay, dominates, snapshot, lean_q, lean_w
from mixed_cost_check import apply_operation, operation_cost, minimum_program, cost

SCHEMA = "fujimoto-reference-calibration/v2"
SOURCE = "3d7762ff0ee83ca9cdfae310fd4b35374c6c2ada"
MODEL = "Fujimoto.Calibration.Profile/v2"
ORDER = "paper, count, total_bound_mm, ideal_bound_mm, model_bound_mm, shortest witness, lexicographic witness"
KINDS = ("actual_fraction", "nominal_distance")
DEFAULT_HALF = tuple(map(Q, (".10", ".10", ".12", ".06", ".08", ".10", ".10", ".10")))
DEFAULT_DIVISION = tuple(map(Q, (".30", ".30", ".30", ".36", ".36", ".36", ".36", ".36")))


@dataclass(frozen=True)
class ProfileSettings:
    target: Q = Q(4, 5)
    target_kind: str = "actual_fraction"
    nominal_length_mm: Q = Q(150)
    length_lo_mm: Q = Q(149)
    length_hi_mm: Q = Q(151)
    tolerance_mm: Q = Q(1, 4)
    half_profile_mm: tuple[Q, ...] = DEFAULT_HALF
    division_profile_mm: tuple[Q, ...] = DEFAULT_DIVISION
    count_budget: int = 8
    paper_budget: int = 12
    division_cost: int = 3
    half_cost: int = 1

    def __post_init__(self):
        if self.target_kind not in KINDS or not 0 <= self.target <= 1:
            raise ValueError("unknown target kind or out-of-range target")
        if not 0 < self.length_lo_mm <= self.nominal_length_mm <= self.length_hi_mm:
            raise ValueError("ordered positive length band required")
        if self.tolerance_mm < 0:
            raise ValueError("negative tolerance")
        if not 0 <= self.count_budget <= 8 or not 0 <= self.paper_budget <= 24:
            raise ValueError("count cap 8, paper cap 24")
        if not 1 <= self.division_cost <= 24 or not 1 <= self.half_cost <= 24:
            raise ValueError("positive paid weights required")
        for profile in (self.half_profile_mm, self.division_profile_mm):
            if len(profile) != self.count_budget or any(e < 0 for e in profile):
                raise ValueError("one nonnegative allowance per offered paid step required")

    @property
    def fixed_target_mm(self):
        return self.target * self.nominal_length_mm

    def allowance_mm(self, op, paid_before):
        if op == "flip":
            return Q(0)
        profile = self.half_profile_mm if op == "half" else self.division_profile_mm
        return profile[paid_before]

    def allowance(self, op, paid_before):
        return self.allowance_mm(op, paid_before) / self.length_lo_mm

    def data(self):
        return {k: str(v) if isinstance(v,Q) else [str(e) for e in v] if isinstance(v,tuple) else v
                for k,v in vars(self).items()}


def bound_at_target(s, lo, hi):
    if s.target_kind == "actual_fraction":
        return s.length_hi_mm * max(s.target-lo, hi-s.target)
    return max(s.fixed_target_mm-s.length_lo_mm*lo, s.length_hi_mm*hi-s.fixed_target_mm)


def objective(x, s):
    return (x.paper, x.count, bound_at_target(s,x.ideal,x.ideal),
            s.length_hi_mm*max(x.ideal-x.lo,x.hi-x.ideal), bound_at_target(s,x.lo,x.hi))


def rank(x, s):
    p,c,b,e,t=objective(x,s)
    return p,c,t,b,e,len(x.program),x.program


def row(x,s):
    p,c,b,e,t=objective(x,s);path=replay(x.program,s)
    trace=[snapshot(path[0])]
    for op,before,after in zip(x.program,path,path[1:]):
        trace.append(dict(snapshot(after),op=op,residual_mm=str(s.allowance_mm(op,before.count)),
                          residual_normalized=str(s.allowance(op,before.count))))
    return dict(program=list(x.program),**snapshot(x),ideal_bound_mm=str(b),model_bound_mm=str(e),total_bound_mm=str(t),
                nominal_exact=x.ideal==s.target,ideal_guaranteed_exact=b==0,
                accepted=t<=s.tolerance_mm,trace=trace)


def select(s):
    frontier={};counts=[]
    for layer in reachable(s):
        counts.append(len(layer))
        for x in layer:
            o=objective(x,s)
            if o in frontier:
                if rank(x,s)<rank(frontier[o],s):frontier[o]=x
            elif not any(dominates(k,o) for k in frontier):
                for k in [k for k in frontier if dominates(o,k)]:del frontier[k]
                frontier[o]=x
    rows=[row(x,s) for x in sorted(frontier.values(),key=lambda x:rank(x,s))]
    selected=next((r for r in rows if r["accepted"]),None)
    oracle=None
    if s.target.denominator<=4096:
        w=minimum_program(s.target.numerator,s.target.denominator)
        n=cost(s.target.numerator,s.target.denominator);v=Q(1)
        for op in w:v=apply_operation(op,v)
        assert v==s.target and sum(operation_cost(op) for op in w)==n
        oracle={"nominal_fraction_minimum_paid_count":n,"program":list(w)}
    floor=(s.fixed_target_mm*(s.length_hi_mm-s.length_lo_mm)/(s.length_hi_mm+s.length_lo_mm)
           if s.target_kind=="nominal_distance" else Q(0))
    return dict(schema=SCHEMA,source_base=SOURCE,model=MODEL,settings=s.data(),selection_order=ORDER,
                states_by_paid_level=counts,ideal_count_oracle=oracle,pareto=rows,selected=selected,
                ideal_width_floor_mm=str(floor),
                status="within_model_tolerance" if selected else "no_certificate_within_declared_budgets")


def comparison(start,length,binary,midpoint):
    """Exact matched complete 12-fold blocks, separate mm residual boxes.
    Positive affine weights give exact extrema; every intermediate mark is checked.
    """
    if not 0<=start<=1 or length<=0 or len(binary)!=len(midpoint) or len(binary)%12:
        raise ValueError("positive length, legal start and equal complete 12-fold blocks required")
    if any(e<0 for e in (*binary,*midpoint)):raise ValueError("negative crease residual")
    t=Q(4,5);result={}
    for key,budgets in (("binary",binary),("midpoint",midpoint)):
        nominal=lower=upper=start*length;legal=True;steps=[]
        if key=="binary":
            for i,eps in enumerate(budgets):
                edge=(0,0,length,length)[i%4]
                nominal=(nominal+edge)/2
                lower,upper=(lower+edge)/2-eps,(upper+edge)/2+eps
                legal &= 0<=lower<=upper<=length
                steps.append((nominal,lower,upper))
        else:
            for i in range(0,len(budgets),3):
                e1,e2,e3=budgets[i:i+3]
                a,al,ah=nominal/2,lower/2-e1,upper/2+e1
                # Reuse the original guess, with its actual residual.
                b,bl,bh=(a+nominal)/2,(al+lower)/2-e2,(ah+upper)/2+e2
                nominal,lower,upper=(b+length)/2,(bl+length)/2-e3,(bh+length)/2+e3
                legal &= all(0<=lo<=hi<=length for lo,hi in ((al,ah),(bl,bh),(lower,upper)))
                steps.extend(((a,al,ah),(b,bl,bh),(nominal,lower,upper)))
        rounds=len(budgets)//(4 if key=="binary" else 3)
        gain=(Q(1,16) if key=="binary" else Q(3,8))**rounds
        assert nominal==length*(t+gain*(start-t))
        result[key]=dict(folds=len(budgets),rounds=rounds,gain=str(gain),
                         ideal_error_mm=str(abs(nominal-length*t)),model_bound_mm=str(upper-nominal),
                         total_bound_mm=str(max(length*t-lower,upper-length*t)),legal_all_prefixes=bool(legal),
                         interval_mm=[str(lower),str(upper)],trace_mm=[[str(v),str(lo),str(hi)] for v,lo,hi in steps])
    return result


def lean_witness(cert):
    """Emit ordinary kernel-checkable candidate proofs (not native_decide)."""
    s=cert["settings"];lo=lean_q(s["length_lo_mm"]);hi=lean_q(s["length_hi_mm"])
    target=lean_q(s["target"]);tol=lean_q(s["tolerance_mm"]);fixed=lean_q(Q(s["target"])*Q(s["nominal_length_mm"]))
    base=["import FujimotoOrigami.CalibrationProfiles","open Fujimoto.Calibration",
          "set_option maxHeartbeats 4000000",f"-- Source base {SOURCE}",""]
    if s["target_kind"]=="nominal_distance":
        floor=lean_q(cert["ideal_width_floor_mm"])
        base += [f"example : {fixed} * ({hi} - {lo}) / ({hi} + {lo}) = {floor} := by norm_num",
                 f"example (x : ℚ) : {floor} ≤ (Profile.distanceBox {lo} {hi} ⟨x,x⟩).worst {fixed} := by",
                 f"  have h := Profile.nominal_width_floor (x := x) (d := {fixed}) (l := {lo}) (u := {hi}) (by norm_num) (by norm_num)",
                 f"  norm_num at h ⊢; exact h",""]
    for i,r in enumerate(cert["pareto"]):
        ops=lean_w(r["program"]);name=f"p{i}"
        terms=", ".join(f"⟨Op.{v['op']}, {lean_q(v['residual_mm'])}⟩" for v in r["trace"][1:])
        box=f"(⟨{lean_q(r['interval'][0])}, {lean_q(r['interval'][1])}⟩ : Interval ℚ)"
        check=f"norm_num [{name}, Profile.checked, Profile.normalize, Profile.Step.Valid, Profile.Step.advance, Interval.Valid, Interval.step, Op.eval]"
        if s["target_kind"]=="actual_fraction":
            index=f"Profile.fractionBound {hi} {box} {target}";lemma="rational_physical_fraction"
            t_arg=f"(t := {target})";conclusion=f"|actual - L * (↑{target} : ℝ)| ≤ (↑{tol} : ℝ)"
        else:
            index=f"(Profile.distanceBox {lo} {hi} {box}).worst {fixed}";lemma="rational_physical_distance"
            t_arg=f"(target := {fixed})";conclusion=f"|actual - (↑{fixed} : ℝ)| ≤ (↑{tol} : ℝ)"
        bound="norm_num [Profile.fractionBound, Profile.distanceBox, Interval.worst, max_def]"
        base += [f"def {name} : List (Profile.Step ℚ) := [{terms}]",
                 f"example : {name}.map Profile.Step.op = {ops} := by rfl",
                 f"example : evalProgram {ops} (1 : ℚ) = {lean_q(r['ideal'])} := by norm_num [evalProgram, Op.eval]",
                 f"example : programCharge 1 1 {ops} = {r['paid_count']} := by decide",
                 f"example : programCharge {s['division_cost']} {s['half_cost']} {ops} = {r['paper_cost']} := by decide",
                 f"private theorem {name}_check : Profile.checked (Profile.normalize {lo} {name}) ⟨1,1⟩ = some {box} := by {check}",
                 f"example : {index} = {lean_q(r['total_bound_mm'])} := by {bound}",
                 f"private theorem {name}_tol : {'¬ ' if not r['accepted'] else ''}({index} ≤ {tol}) := by {bound}",
                 f"example : ∃ y, Profile.Runs (Profile.normalize {lo} {name}) 1 y ∧ |y - {target}| = Interval.worst {box} {target} := by",
                 f"  exact Profile.checked_edge_worst {name}_check {target}"]
        if r["accepted"]:
            base += [f"example (L actual : ℝ) (hL : (↑{lo} : ℝ) ≤ L) (hu : L ≤ (↑{hi} : ℝ))",
                     f"    (hr : Profile.PhysicalRuns L ({name}.map Profile.Step.toReal) L actual) :",
                     f"    {conclusion} := by",
                     f"  exact Profile.{lemma} (p := {name}) (l := {lo}) (u := {hi}) {t_arg} (tol := {tol}) (J := {box})",
                     f"    {name}_check (by norm_num) {name}_tol hL hu",
                     f"    (by norm_num [{name}, Profile.Step.toReal, List.mem_cons, List.mem_nil_iff]) hr"]
        base.append("")
    return "\n".join(base)+"\n"


def main():
    p=argparse.ArgumentParser(description=__doc__);defaults=ProfileSettings()
    for k,v in vars(defaults).items():
        opt="--"+k.replace("_","-")
        if isinstance(v,tuple):p.add_argument(opt,type=lambda s:tuple(map(Q,s.split(","))) if s else (),default=None)
        else:p.add_argument(opt,type=type(v),default=v)
    p.add_argument("--output",type=Path);p.add_argument("--lean-output",type=Path);a=p.parse_args()
    kw={k:v for k,v in vars(a).items() if k not in ("output","lean_output")}
    for k in ("half_profile_mm","division_profile_mm"):
        if kw[k] is None:kw[k]=getattr(defaults,k)[:a.count_budget]
    try:cert=select(ProfileSettings(**kw))
    except ValueError as e:p.error(str(e))
    data=json.dumps(cert,indent=2,sort_keys=True)+"\n"
    if a.output:a.output.write_text(data)
    else:print(data,end="")
    if a.lean_output:a.lean_output.write_text(lean_witness(cert))


if __name__=="__main__":main()
