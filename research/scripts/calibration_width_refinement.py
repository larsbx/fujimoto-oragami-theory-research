#!/usr/bin/env python3
"""Adaptive, exact-rational width refinement and interval Pareto certificates.

Lower-only row checks plus upper witnesses suffice for coverage. Exactness
of every retained state is no longer a prerequisite for an exact frontier
or for a robust optimal-selection certificate. The source model is unchanged.
"""
from __future__ import annotations

import argparse
from dataclasses import replace
from fractions import Fraction as Q
import json
from pathlib import Path

from calibration_profiles import ProfileSettings, select as conservative, objective as old_objective
from calibration_search_certificate import shortlex
from calibration_width_optimizer import (
    CASES, SOURCE, State, add, canonical, digest, fraction_bounds, nonnegative,
    pair, rank, reachable, row, row_status, scale, settings, shift, weak,
)
from check_calibration_profiles import check as check_conservative, load_json, require

SCHEMA = "fujimoto-width-refinement/v1"
CHECKPOINT = "d167fc70568be73224b3305ee32aeb7954aaedba"
BROAD = ProfileSettings(target=Q(3,8),nominal_length_mm=Q(20),
    length_lo_mm=Q(1),length_hi_mm=Q(10000),tolerance_mm=Q(1,4),
    count_budget=4,paper_budget=10,half_profile_mm=tuple(map(Q,("1/20","3/50","2/25","11/100"))),
    division_profile_mm=tuple(map(Q,("1/5","19/100","6/25","1/10"))))
QUERIES = {**CASES,
           "broad": BROAD,
           "broad-root": replace(BROAD,target=Q(1),tolerance_mm=Q(0)),
           "broad-refused": replace(BROAD,tolerance_mm=Q(0)),
           "broad-cheap": replace(BROAD,division_cost=1,half_cost=3,paper_budget=12),
           "broad-cheap-select": replace(BROAD,division_cost=1,half_cost=2,paper_budget=10),
           "broad-cheap-refused": replace(BROAD,division_cost=1,half_cost=3,paper_budget=12,target=Q(3,7))}
MAX_DEPTH = 8  # executable resource limit, not a theorem hypothesis


def sign_pair(x,t,m):
    pl,dl=pair(x.low); ph,dh=pair(x.high)
    return (add(add(shift(scale(dl,m)),scale(dl,-t)),pl),
            add(add(shift(scale(dh,m)),scale(dh,t)),scale(ph,Q(-1))))


def subdivided_sign(x,t,m,depth,l,u):
    """Check both signs on each inverse-width subinterval; no sampling claim."""
    pl,ph=sign_pair(x,t,m)
    def check(a,b,n):
        if nonnegative(pl,a,b) and nonnegative(ph,a,b):
            return True
        if n==0:
            return False
        c=(a+b)/2
        return check(a,c,n-1) and check(c,b,n-1)
    return check(1/u,1/l,depth)


def mesh_lower(samples,t):
    return max(L*max(t-a,b-t) for L,(a,b) in samples)


def sample_boxes(x,s,depth):
    n=2**depth; l,u=s.length_lo_mm,s.length_hi_mm
    return [(L,x.box(L)) for i in range(n+1) for L in [l+(u-l)*i/n]]


def refined_fraction(x,s,t,depth,samples=None):
    l,u=s.length_lo_mm,s.length_hi_mm
    # Same nested enclosures and exact closure as refinedFraction in Lean.
    if samples is None:
        samples=sample_boxes(x,s,depth)
    lo,hi=fraction_bounds(x,s,t,boxes=(samples[0][1],samples[-1][1]))
    for i in range(1,depth+1):
        if lo==hi:
            break
        m=mesh_lower(samples[::2**(depth-i)],t)
        lo,hi=max(lo,m),min(hi,m+t*(1-t)*(u-l)/2**i)
        if subdivided_sign(x,t,lo,i,l,u):
            hi=lo
    require(lo<=hi,"invalid refined enclosure")
    return lo,hi


def objectives(x,s,depth):
    samples=sample_boxes(x,s,depth)
    ideal=x.base.ideal
    r=refined_fraction(x,s,ideal,depth,samples)
    r_sample=mesh_lower(samples,ideal)
    if s.target_kind=="actual_fraction":
        t=refined_fraction(x,s,s.target,depth,samples)
        t_sample=mesh_lower(samples,s.target)
    else:
        L,(a,_)=samples[0]; U,(_,b)=samples[-1]
        t_sample=max(s.fixed_target_mm-L*a,U*b-s.fixed_target_mm)
        t=t_sample,t_sample
    prefix=old_objective(x.base,s)[:3]
    return (prefix+(r_sample,t_sample),prefix+(r[0],t[0]),prefix+(r[1],t[1]))


def safe_cover(a,r,vals):
    if a.key()==r.key() and shortlex(a.word)<=shortlex(r.word):
        return True
    u,l=vals[a.key()][2],vals[r.key()][0]
    return weak(u,l) and (u!=l or shortlex(a.word)<=shortlex(r.word))


def outer_front(states,vals):
    # Sorting by upper rank means a later witness cannot be required to justify
    # deletion of an earlier one by strict upper-to-lower separation. We rely
    # only on directly checked covers, not on any claim of minimal outer size.
    front=[]
    for x in sorted(states,key=lambda x:rank(x,vals[x.key()][2])):
        if not any(safe_cover(a,x,vals) for a in front):
            front.append(x)
    return tuple(front)


def exact_gate(front,vals):
    return all(vals[x.key()][1]==vals[x.key()][2] for x in front) and all(
        not weak(vals[a.key()][2],vals[b.key()][2]) and
        not weak(vals[b.key()][2],vals[a.key()][2])
        for i,a in enumerate(front) for b in front[i+1:])


def competitor_after(c,a,vals):
    return (c.key()==a.key() and shortlex(c.word)<=shortlex(a.word)) or \
        rank(c,vals[c.key()][2])<=rank(a,vals[a.key()][0])


def decide(front,vals,tol):
    if all(vals[a.key()][0][-1]>tol for a in front):
        return "refused",None
    for c in front:
        if vals[c.key()][2][-1]<=tol and all(
            vals[a.key()][0][-1]>tol or competitor_after(c,a,vals) for a in front):
            return "chosen",c
    return "unresolved",None


def result_row(x,s,vals):
    sample,lo,hi=vals[x.key()]
    return dict(**row(x,s,(lo,hi)),sampled_lower=list(map(str,sample)))


def produce(s,depth,check=True):
    require(type(depth) is int and 0<=depth<=MAX_DEPTH,"depth must be integer 0..8")
    layers=list(reachable(s)); states=tuple(x for layer in layers for x in layer)
    vals={x.key():objectives(x,s,depth) for x in states}
    old=conservative(s)
    for x in states:
        sample,lo,hi=vals[x.key()]
        require(weak(sample,lo) and weak(lo,hi) and weak(hi,old_objective(x.base,s)),
                "bounds/refinement/conservative relationship")
    front=outer_front(states,vals)
    covers={x.key():next(i for i,a in enumerate(front) if safe_cover(a,x,vals)) for x in states}
    exact=exact_gate(front,vals)
    decision,chosen=decide(front,vals,s.tolerance_mm)
    if check:
        from check_calibration_width_refinement import independent
        independent(s,depth,states,vals,front,covers,exact,decision,chosen)
        check_conservative(old)
    unresolved=[x for x in states if vals[x.key()][1]!=vals[x.key()][2]]
    safe=next((x for x in front if vals[x.key()][2][-1]<=s.tolerance_mm),None)
    rows=[dict(**result_row(x,s,vals),cover=covers[x.key()]) for x in states]
    report=dict(schema=SCHEMA,source_base=SOURCE,checkpoint_tree=CHECKPOINT,
                settings=s.data(),depth=depth,
                objective_order=["paper","paid","ideal_bound_mm","residual_worst_mm","total_worst_mm"],
                states_by_paid_level=list(map(len,layers)),catalogue_sha256=digest(rows),
                conservative_states_by_paid_level=old["states_by_paid_level"],
                exact_state_count=len(states)-len(unresolved),unresolved_state_count=len(unresolved),
                unresolved=[result_row(x,s,vals) for x in unresolved],
                outer_frontier=[result_row(x,s,vals) for x in front],
                exact_frontier=exact,
                acceptance_counts={k:sum(row_status(vals[x.key()][1:],s)==k for x in states)
                                   for k in ("accepted","refused","unresolved")},
                decision=decision,
                selected=None if chosen is None else result_row(chosen,s,vals),
                safe_candidate_not_optimal=None if chosen is not None or safe is None else result_row(safe,s,vals),
                conservative_selected=old["selected"],conservative_pareto_size=len(old["pareto"]),
                boundary="Conditional fixed-square model only. Width fixed per trajectory; deterministic "
                         "residual allowances, declared paid-depth/paper charges, legal prefixes. "
                         "No measured paper accuracy, probability, physical fold count, foldability or "
                         "structural guarantee. Unresolved bounds do not imply refusal or exactness.")
    return report,states,vals,front,covers,chosen


def verify_report(candidate,expected_settings,expected_depth):
    report,*_=produce(settings(expected_settings),expected_depth)
    require(canonical(candidate)==canonical(report),"report/question/depth omission or substitution")
    return report


def main():
    p=argparse.ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group(required=True)
    g.add_argument("--case",choices=QUERIES)
    g.add_argument("--expected-settings",type=Path)
    p.add_argument("--depth",required=True,type=int)
    p.add_argument("--output",required=True,type=Path)
    p.add_argument("--check-report",type=Path)
    p.add_argument("--proof-dir",type=Path)
    p.add_argument("--replay",action="store_true")
    p.add_argument("--jobs",type=int,default=1)
    p.add_argument("--block-size",type=int,default=16)
    p.add_argument("--group-size",type=int,default=24)
    a=p.parse_args()
    try:
        s=QUERIES[a.case] if a.case else settings(load_json(a.expected_settings))
        require(not a.replay or a.proof_dir is not None,"--replay requires --proof-dir")
        report,states,vals,front,covers,chosen=produce(s,a.depth)
        if a.check_report:
            require(canonical(load_json(a.check_report))==canonical(report),"report/question/depth omission or substitution")
        a.output.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
        print(f"PASS: independent width refinement; {len(states)} states; "
              f"{report['unresolved_state_count']} unresolved; {len(front)} retained; "
              f"exact frontier={report['exact_frontier']}; decision={report['decision']}",flush=True)
        if a.proof_dir:
            from calibration_width_refinement_export import export, replay_modules
            files=export(s,report,states,vals,front,covers,chosen,a.proof_dir,a.block_size,a.group_size)
            if a.replay:
                replay_modules(files,a.jobs)
                print("PASS: full interval catalogue, coverage and decision replay (Lean kernel).")
            else:
                print("Lean replay required.")
    except (ValueError,TypeError,KeyError,IndexError,ZeroDivisionError) as e:
        p.exit(1,"REFUSED: "+str(e)+"\n")


if __name__=="__main__":
    main()
