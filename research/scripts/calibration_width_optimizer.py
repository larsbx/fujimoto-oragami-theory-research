#!/usr/bin/env python3
"""Exact correlated-width bounded catalogue and conservative-model comparison.

The symbolic key retains both homogeneous polynomial pairs in q=1/L,
together with the complete #14 legality/charge state. No cancellation or
sample-based identification is used. Exact sign certificates are attempted
for *all* objective components. A failed sign check produces an enclosure,
not an asserted exact optimum. All data is synthetic conditional model data.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from hashlib import sha256
from itertools import zip_longest
import json
from pathlib import Path

from calibration_profiles import ProfileSettings, select as conservative, objective as old_objective
from calibration_search_certificate import CASES as OLD_CASES, shortlex
from calibration_selector import State as BaseState
from check_calibration_profiles import parse_settings, require, load_json, check as check_conservative

SCHEMA = "fujimoto-width-aware-catalogue/v1"
SOURCE = "9deb2dcbddc48ff45ddc0266e87daead6b32accd"
MODEL = "Fujimoto.Calibration.WidthSearch/v1"
OPS = ("half", "near", "far", "flip")
CASES = {
    **OLD_CASES,
    "fraction-tight": replace(ProfileSettings(), tolerance_mm=Q("0.21")),
    "nominal-tight": replace(ProfileSettings(), target_kind="nominal_distance", tolerance_mm=Q("1.01")),
}
POLY_ONE = ((Q(1), Q(1)),)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"))


def digest(value):
    return sha256(canonical(value).encode()).hexdigest()


def settings(raw):
    s = parse_settings(raw)
    return ProfileSettings(**{k: tuple(v) if isinstance(v, list) else v for k, v in s.items()})


def add(a, b):
    return tuple(x+y for x,y in zip_longest(a,b,fillvalue=Q(0)))


def scale(p, c):
    return tuple(c*x for x in p)


def shift(p):
    return (Q(0),) + p


def horner(p, q):
    v = Q(0)
    for c in reversed(p):
        v = c + q*v
    return v


def affine(p, a, b):
    """Coefficients of p(a+b*x); Horner composition."""
    z = ()
    for c in reversed(p):
        z = add((c,),add(scale(z,a),shift(scale(z,b))))
    return z


def lower(p, h):
    """Lower bound for x in [0,h]; multiplication by x is sign-sensitive."""
    v = Q(0)
    for c in reversed(p):
        v = c + min(Q(0),h*v)
    return v


def nonnegative(p, a, b):
    return lower(affine(p,a,Q(1)),b-a) >= 0 or lower(affine(p,b,Q(-1)),b-a) >= 0


def rf_step(f, op, e):
    if op == "flip":
        return tuple((d-p,d) for p,d in f)
    if op == "half":
        g = ((p/2,d) for p,d in f)
    elif op == "near":
        g = ((p,p+d) for p,d in f)
    elif op == "far":
        g = ((d,p+d) for p,d in f)
    else:
        raise ValueError("unknown op")
    carry = Q(0)
    out = []
    for p,d in g:
        out.append((p+carry,d))
        carry = e*d
    return tuple(out + [(carry,Q(0))])


def pair(f):
    return tuple(zip(*f))


def value(f, q):
    p,d = pair(f)
    den = horner(d,q)
    require(den > 0,"nonpositive denominator in reached state")
    return horner(p,q)/den


@dataclass(frozen=True)
class State:
    base: BaseState = BaseState()
    low: tuple = POLY_ONE
    high: tuple = POLY_ONE

    @property
    def word(self):
        return self.base.program

    def key(self):
        b = self.base
        return ((Q(b.count),Q(b.paper),b.ideal,b.lo,b.hi), *pair(self.low), *pair(self.high))

    def raw(self):
        return dict(program=list(self.word),paid_count=self.base.count,paper_cost=self.base.paper,
                    ideal=str(self.base.ideal),lower_width_box=[str(self.base.lo),str(self.base.hi)],
                    low_coefficients=[[str(p),str(d)] for p,d in self.low],
                    high_coefficients=[[str(p),str(d)] for p,d in self.high])

    def box(self,L):
        return value(self.low,1/L),value(self.high,1/L)

    def advance(self,op,s):
        y = self.base.advance(op,s)
        if y is None:
            return None
        a,b=(self.high,self.low) if op in ("far","flip") else (self.low,self.high)
        e=s.allowance_mm(op,self.base.count)
        return State(y,rf_step(a,op,-e),rf_step(b,op,e))


def reachable(s):
    """All paid-depth layers, closing free flips even at the final depth."""
    x=State()
    layer={v.key():v for v in (x,x.advance("flip",s))}
    for n in range(s.count_budget+1):
        yield tuple(sorted(layer.values(),key=State.key))
        if n==s.count_budget:
            break
        nxt={}
        for x in layer.values():
            for op in OPS[:3]:
                y=x.advance(op,s)
                if y is None:
                    continue
                for v in (y,y.advance("flip",s)):
                    k=v.key()
                    if k not in nxt or shortlex(v.word)<shortlex(nxt[k].word):
                        nxt[k]=v
        layer=nxt


def sharp(x,s,t,m,positivity=nonnegative):
    pl,dl=pair(x.low);ph,dh=pair(x.high)
    low=add(add(shift(scale(dl,m)),scale(dl,-t)),pl)
    high=add(add(shift(scale(dh,m)),scale(dh,t)),scale(ph,Q(-1)))
    a,b=1/s.length_hi_mm,1/s.length_lo_mm
    return positivity(low,a,b) and positivity(high,a,b)


def fraction_bounds(x,s,t,positivity=nonnegative,boxes=None):
    l,u=s.length_lo_mm,s.length_hi_mm
    (a,b),(c,d)=boxes if boxes is not None else (x.box(l),x.box(u))
    m=max(l*max(t-a,b-t),u*max(t-c,d-t))
    if sharp(x,s,t,m,positivity):
        return m,m
    old=u*max(t-x.base.lo,x.base.hi-t)
    return m,min(old,m+t*(1-t)*(u-l))


def objectives(x,s,positivity=nonnegative,boxes=None):
    l,u=s.length_lo_mm,s.length_hi_mm
    boxes=boxes if boxes is not None else (x.box(l),x.box(u))
    r=fraction_bounds(x,s,x.base.ideal,positivity,boxes)
    if s.target_kind=="actual_fraction":
        t=fraction_bounds(x,s,s.target,positivity,boxes)
    else:
        a,_=boxes[0];_,b=boxes[1]
        t0=max(s.fixed_target_mm-l*a,u*b-s.fixed_target_mm)
        t=(t0,t0)
    prefix=old_objective(x.base,s)[:3]
    lo=prefix+(r[0],t[0]);hi=prefix+(r[1],t[1])
    require(all(a<=b for a,b in zip(lo,hi)),"inconsistent enclosure")
    return lo,hi


def rank(x,o):
    p,n,b,r,t=o
    return p,n,t,b,r,*shortlex(x.word)


def weak(a,b):
    return all(x<=y for x,y in zip(a,b))


def front_of(states, vals):
    """Exact Pareto frontier only; no pruning on unresolved objective boxes."""
    front={}
    for x in states:
        lo,hi=vals[x.key()]
        require(lo==hi,"unresolved vector cannot enter an exact Pareto claim")
        if lo in front:
            if shortlex(x.word)<shortlex(front[lo].word):
                front[lo]=x
        elif not any(weak(o,lo) for o in front):
            front={o:y for o,y in front.items() if not weak(lo,o)}
            front[lo]=x
    return tuple(sorted(front.values(),key=lambda x:rank(x,vals[x.key()][0])))


def row(x,s,v):
    lo,hi=v
    return dict(**x.raw(),lower_objective=list(map(str,lo)),upper_objective=list(map(str,hi)),
                tolerance_status="accepted" if hi[-1]<=s.tolerance_mm else
                "refused" if lo[-1]>s.tolerance_mm else "unresolved",
                exact=lo==hi)


def tolerance_comparison(front,vals,old,s):
    thresholds=sorted({s.tolerance_mm,Q(".25"),Q(".21"),Q(".208"),Q(".203"),Q(".2021"),Q(".202"),
                       Q("1.02"),Q("1.01"),Q("1.003"),Q("1.0021"),Q("1.002")})
    if s.target_kind=="actual_fraction":
        thresholds=[t for t in thresholds if t<1 or t==s.tolerance_mm]
    else:
        thresholds=[t for t in thresholds if t>=1 or t in (Q(".25"),s.tolerance_mm)]
    out=[]
    for tol in thresholds:
        x=next((x for x in front if vals[x.key()][0][-1]<=tol),None)
        y=next((r for r in old["pareto"] if Q(r["total_bound_mm"])<=tol),None)
        new=None if x is None else dict(program=list(x.word),paper=x.base.paper,paid=x.base.count,
                                       total_mm=str(vals[x.key()][0][-1]))
        prior=None if y is None else dict(program=y["program"],paper=y["paper_cost"],paid=y["paid_count"],
                                          total_mm=y["total_bound_mm"])
        out.append(dict(tolerance_mm=str(tol),correlated=new,conservative=prior))
    return out


def produce(s,check=True):
    layers=list(reachable(s))
    states=tuple(x for l in layers for x in l)
    vals={x.key():objectives(x,s) for x in states}
    if check:
        from check_calibration_width_optimizer import independent
        independent(s,states,vals)
    old=conservative(s)
    if check:
        check_conservative(old)
    projection={}
    for x in states:
        projection.setdefault(x.base.key(),set()).add(x.key())
        require(weak(vals[x.key()][1],old_objective(x.base,s)),"new upper worsens conservative bound")
    require(len(projection)==sum(old["states_by_paid_level"]),"conservative projection count mismatch")
    unresolved=[x for x in states if vals[x.key()][0]!=vals[x.key()][1]]
    front=None if unresolved else front_of(states,vals)
    chosen=None if front is None else next((x for x in front if vals[x.key()][0][-1]<=s.tolerance_mm),None)
    # On an unresolved case provide a rigorous status for every retained state,
    # and a sound feasible candidate if available, without claiming minimal rank.
    feasible=[x for x in states if vals[x.key()][1][-1]<=s.tolerance_mm]
    safe=min(feasible,key=lambda x:rank(x,vals[x.key()][1])) if feasible else None
    report=dict(schema=SCHEMA,source_base=SOURCE,model=MODEL,settings=s.data(),
                state_key="lower-width full state; padded low/high P,D coefficients in q=1/L; no gcd quotient",
                objective_order=["paper","paid","ideal_bound_mm","residual_worst_mm","total_worst_mm"],
                states_by_paid_level=list(map(len,layers)),
                conservative_states_by_paid_level=old["states_by_paid_level"],
                conservative_keys_split=sum(len(xs)>1 for xs in projection.values()),
                catalogue_sha256=digest([row(x,s,vals[x.key()]) for x in states]),
                exact_state_count=len(states)-len(unresolved),
                unresolved_state_count=len(unresolved),
                unresolved=[row(x,s,vals[x.key()]) for x in unresolved],
                pareto=None if front is None else [row(x,s,vals[x.key()]) for x in front],
                selected=None if chosen is None else row(chosen,s,vals[chosen.key()]),
                safe_candidate_not_optimal=None if front is not None or safe is None else row(safe,s,vals[safe.key()]),
                acceptance_counts={k:sum(row_status(vals[x.key()],s)==k for x in states)
                                   for k in ("accepted","refused","unresolved")},
                status=("unresolved_exact_ranking" if front is None else
                        "exact_model_acceptance" if chosen else "exact_model_refusal"),
                conservative_selected=old["selected"],
                conservative_pareto_size=len(old["pareto"]),
                tolerance_comparison=None if front is None else tolerance_comparison(front,vals,old,s),
                boundary="conditional fixed-square model only; profile charges and residual limits are assumptions; "
                         "no paper observations, physical validation, structural or unrestricted folding claim")
    return report,states,vals,front,chosen


def verify_report(candidate, expected):
    """The expected configuration is independent of candidate['settings']."""
    s=settings(expected)
    report,*_=produce(s)
    require(canonical(candidate)==canonical(report),"report/question omission or substitution")
    return report


def row_status(v,s):
    lo,hi=v
    return "accepted" if hi[-1]<=s.tolerance_mm else "refused" if lo[-1]>s.tolerance_mm else "unresolved"


def main():
    p=argparse.ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group(required=True)
    g.add_argument("--case",choices=CASES)
    g.add_argument("--expected-settings",type=Path)
    p.add_argument("--output",type=Path,required=True)
    p.add_argument("--check-report",type=Path)
    p.add_argument("--proof-dir",type=Path)
    p.add_argument("--replay",action="store_true")
    p.add_argument("--jobs",type=int,default=1)
    p.add_argument("--block-size",type=int,default=16)
    p.add_argument("--group-size",type=int,default=24)
    a=p.parse_args()
    try:
        s=CASES[a.case] if a.case else settings(load_json(a.expected_settings))
        require(not a.replay or a.proof_dir is not None,"--replay requires --proof-dir")
        report,states,vals,front,chosen=produce(s)
        if a.check_report:
            require(canonical(load_json(a.check_report))==canonical(report),"report/question omission or substitution")
        a.output.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
        print(f"PASS: independent width catalogue; {len(states)} states; "
              f"{report['unresolved_state_count']} unresolved; "
              f"{len(front) if front is not None else 'unresolved'} exact frontier",flush=True)
        if a.proof_dir:
            from calibration_width_export import export, replay_modules
            require(front is not None,"cannot export an exact Pareto certificate with unresolved objective vectors")
            files=export(s,report,states,vals,front,chosen,a.proof_dir,a.block_size,a.group_size)
            if a.replay:
                replay_modules(files,a.jobs)
                print("PASS: full correlated-width catalogue and Pareto certificate replay (Lean kernel).")
            else:
                print("Lean replay required.")
    except (ValueError,TypeError,KeyError,IndexError,ZeroDivisionError) as e:
        p.exit(1,"REFUSED: "+str(e)+"\n")


if __name__=="__main__":
    main()
