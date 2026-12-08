#!/usr/bin/env python3
"""Fixed-width correlated extrema for a literal v2 reference program.

Exact rational evaluation of the same absolute residual profile at each
width. A named or explicit independent question must match the parent v2
certificate. This is a per-program analysis; the old conservative-state
deduplication/Pareto proof is NOT a proof of optimality for these new bounds.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path

from calibration_search_certificate import CASES, bind_settings, lean_settings
from calibration_profiles import ProfileSettings
from calibration_profiles import lean_q, lean_w
from check_calibration_profiles import check, f, load_json, require, parse_settings

SCHEMA = "fujimoto-correlated-width/v1"
BASE = "7c0213f520af701ffee6d8a360f6414a651d25e7"
OPS = ("half", "near", "far", "flip")


def digest(c):
    return sha256(json.dumps(c, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def step_profile(s, word):
    require(type(word) in (list, tuple) and all(type(o) is str and o in OPS for o in word), "program")
    require(len(word) <= 2*s.count_budget+1, "bounded word length")
    profile=[];paid=paper=0
    for op in word:
        n=paid+int(op!="flip")
        k=paper+(0 if op=="flip" else s.half_cost if op=="half" else s.division_cost)
        require(n<=s.count_budget and k<=s.paper_budget, "budget")
        profile.append((op,s.allowance_mm(op,paid)))
        paid,paper=n,k
    return profile,paid,paper


def normalized_box(profile, L):
    require(L>0, "positive length")
    a=b=Q(1)
    for op,eps in profile:
        x,y=f(op,a),f(op,b)
        a,b=min(x,y)-eps/L,max(x,y)+eps/L
        require(0<=a<=b<=1, "illegal width profile prefix")
    return L*a,L*b


def dimensional_box(profile, L):
    """Independent absolute-coordinate replay; never normalize residuals."""
    require(L>0,"positive length")
    a=b=L
    def geom(op,x):
        require(0<=x<=L,"physical input domain")
        if op=="half":return x/2
        if op=="flip":return L-x
        if op=="near":return L*x/(L+x)
        if op=="far":return L*L/(L+x)
        raise ValueError("unknown op")
    for op,eps in profile:
        x,y=geom(op,a),geom(op,b)
        a,b=min(x,y)-eps,max(x,y)+eps
        require(0<=a<=b<=L,"illegal dimensional prefix")
    return a,b


def evaluate(cert,expected,depth,word=None,box=normalized_box):
    require(type(depth) is int and 0<=depth<=8,"mesh depth must be 0..8")
    check(cert)
    s=bind_settings(cert,expected)
    if word is None:
        require(cert["selected"] is not None,"no conservative selection; supply a literal program")
        word=cert["selected"]["program"]
    profile,paid,paper=step_profile(s,word)
    l,u,t=s.length_lo_mm,s.length_hi_mm,s.target
    # The source theorem requires acceptance at l, and guarantees every
    # later cell is legal. We nevertheless check every evaluated prefix.
    samples=[]
    n=2**depth
    for i in range(n+1):
        L=l+(u-l)*Q(i,n)
        a,b=box(profile,L)
        samples.append((L,a,b,max(t*L-a,b-t*L)))
    l0,a0,b0,_=samples[0];u0,a1,b1,_=samples[-1]
    require(l0==l and u0==u,"missing band endpoints")
    for (x,a,b,_),(y,c,d,_) in zip(samples,samples[1:]):
        require(0<=c-a<=y-x and 0<=d-b<=y-x,"paired endpoint discrepancy")
    lo,hi=a0/l,b0/l
    nominal_target=s.fixed_target_mm
    worst=max(nominal_target-a0,b1-nominal_target)
    lower=max(v for _,_,_,v in samples)
    upper=lower+t*(1-t)*(u-l)/n
    old_fraction=u*max(t-lo,hi-t)
    old_distance=max(nominal_target-a0,u*hi-nominal_target)
    require(worst<=old_distance,"nominal enclosure discrepancy")
    exact=None
    # These two literal, one-division fifths programs have a proved analytic
    # maximum at the minimum width. General programs still use the mesh.
    if t==Q(4,5) and list(word) in (["half","half","far"],["half","half","far","half","half","flip"]):
        E=profile[0][1]/2+profile[1][1]
        require(E/l<=Q(1,4),"single-division symmetric prefix domain")
        exact=E/(Q(5,4)*(Q(5,4)-E/l))+profile[2][1]
        if len(profile)==6:exact=exact/4+profile[3][1]/2+profile[4][1]
        require(exact==lower==samples[0][3],"analytic and sampled extrema differ")
    best=next((L,a,b) for L,a,b,v in samples if v==lower)
    fixed_at=(l,a0) if nominal_target-a0>=b1-nominal_target else (u,b1)
    return dict(
        schema=SCHEMA,source_base=BASE,parent_certificate_sha256=digest(cert),
        settings=s.data(),program=list(word),paid_count=paid,paper_cost=paper,
        profile=[{"op":o,"residual_mm":str(e)} for o,e in profile],depth=depth,
        interval_at_length_lo=[str(a0/l),str(b0/l)],interval_at_length_hi=[str(a1/u),str(b1/u)],
        physical_distance_range_mm=[str(a0),str(b1)],
        fixed_target_mm=str(nominal_target),
        fixed_distance_worst_mm=str(worst),fixed_distance_attainer=[str(x) for x in fixed_at],
        previous_fixed_distance_bound_mm=str(old_distance),
        fraction_lower_mm=str(lower),fraction_upper_mm=str(upper),
        fraction_attainer_width_mm=str(best[0]),
        fraction_attainer_distance_mm=str(best[1] if best[0]*t-best[1]>=best[2]-best[0]*t else best[2]),
        fraction_gap_mm=str(upper-lower),previous_fraction_bound_mm=str(old_fraction),
        combined_fraction_upper_mm=str(min(old_fraction,upper)),
        fraction_exact_mm=None if exact is None else str(exact),
        width_samples=[[str(x),str(a),str(b),str(v)] for x,a,b,v in samples],
        boundary="literal_program_only; no re-ranked selector or empirical validation")


def verify(report,cert,expected,word=None,depth=None):
    require(type(report) is dict and type(report.get("depth")) is int,"report structure")
    if depth is not None:require(report["depth"]==depth,"mesh-depth substitution")
    # Word binding is external; never let a coherent report substitute another
    # program simply by changing all of its dependent data.
    want=evaluate(cert,expected,report["depth"],word,box=dimensional_box)
    require(json.dumps(report,sort_keys=True)==json.dumps(want,sort_keys=True),"width report omission/substitution")
    return want


def lean_witness(r):
    """The report is untrusted; ordinary Lean checks the endpoint and mesh numbers."""
    s=r["settings"];l=lean_q(s["length_lo_mm"]);u=lean_q(s["length_hi_mm"])
    t=lean_q(s["target"]);d=lean_q(r["fixed_target_mm"])
    e=lean_q(r["fixed_distance_worst_mm"])
    old=lean_q(r["previous_fraction_bound_mm"]);combined=lean_q(r["combined_fraction_upper_mm"])
    raw=parse_settings(s)
    cs=ProfileSettings(**{k:tuple(v) if isinstance(v,list) else v for k,v in raw.items()})
    a,b=[f"⟨{lean_q(x[0])},{lean_q(x[1])}⟩" for x in (r["interval_at_length_lo"],r["interval_at_length_hi"])]
    steps=", ".join(f"⟨Op.{v['op']},{lean_q(v['residual_mm'])}⟩" for v in r["profile"])
    z=f"⟨{lean_q(r['fraction_lower_mm'])},{lean_q(r['fraction_upper_mm'])}⟩"
    lines=["import FujimotoOrigami.CalibrationWidthSpecial","import FujimotoOrigami.CalibrationSearch","open Fujimoto.Calibration",
           "open Fujimoto.Calibration.Width","set_option maxHeartbeats 20000000",
           "set_option maxRecDepth 20000",
           f"-- Parent certificate {r['parent_certificate_sha256']}",
           f"def cfg : Search.Settings := {lean_settings(cs)}",
           f"def word : List Op := {lean_w(r['program'])}",
           f"def p : List (Profile.Step ℚ) := [{steps}]",
           "theorem cfg_valid : cfg.Valid := by decide +kernel",
           "theorem profile_binding : p = cfg.steps 0 word := by decide +kernel",
           f"def A : Interval ℚ := {a}",f"def B : Interval ℚ := {b}",
           f"def Z : Bounds ℚ := {z}",
           f"example : p.map Profile.Step.op = {lean_w(r['program'])} := by rfl",
           f"example : programCharge 1 1 (p.map Profile.Step.op) = {r['paid_count']} := by decide +kernel",
           f"example : programCharge {s['division_cost']} {s['half_cost']} (p.map Profile.Step.op) = {r['paper_cost']} := by decide +kernel",
           "theorem profile_valid : ∀ s ∈ p, s.Valid := by",
           "  norm_num [p,Profile.Step.Valid,List.mem_cons,List.mem_nil_iff]",
           f"theorem lo_checked : Profile.checked (Profile.normalize {l} p) ⟨1,1⟩ = some A := by decide +kernel",
           f"theorem hi_checked : Profile.checked (Profile.normalize {u} p) ⟨1,1⟩ = some B := by decide +kernel",
           "theorem source_admitted : ∃ y, Search.run cfg Search.State.initial word = some y ∧ y.box = A := by",
           "  apply Search.run_of_checked (Search.initial_valid cfg)",
           "  · change Profile.checked (Profile.normalize cfg.lengthLo (cfg.steps 0 word)) ⟨1,1⟩ = some A",
           "    rw [← profile_binding]; exact lo_checked",
           "  · decide +kernel",
           "  · decide +kernel",
           f"theorem nominal_value : distanceWorst {l} {u} A B {d} = {e} := by decide +kernel",
           f"theorem nominal_sharp :",
           f"    (∀ L x : ℝ, (↑{l}:ℝ) ≤ L → L ≤ (↑{u}:ℝ) → Profile.PhysicalRuns L (p.map Profile.Step.toReal) L x →",
           f"      |x-(↑{d}:ℝ)| ≤ (↑{e}:ℝ)) ∧",
           f"    ∃ L x : ℝ, (↑{l}:ℝ) ≤ L ∧ L ≤ (↑{u}:ℝ) ∧ Profile.PhysicalRuns L (p.map Profile.Step.toReal) L x ∧",
           f"      |x-(↑{d}:ℝ)| = (↑{e}:ℝ) := by",
           f"  have h := rational_distance_exact (t := {d}) (by norm_num) (by norm_num) profile_valid lo_checked hi_checked",
           "  rw [nominal_value] at h; exact h",
           f"theorem nominal_improvement : distanceWorst {l} {u} A B {d} ≤ (Profile.distanceBox {l} {u} A).worst {d} :=",
           f"  distance_sharper (by norm_num) (by norm_num) p profile_valid lo_checked hi_checked {d}",
           f"theorem mesh_numbers : mesh p {t} {r['depth']} {l} {u} = some Z := by decide +kernel",
           f"theorem fractional_enclosure :",
           f"    (∀ L x : ℝ, (↑{l}:ℝ) ≤ L → L ≤ (↑{u}:ℝ) → Profile.PhysicalRuns L (p.map Profile.Step.toReal) L x →",
           f"      |x-L*(↑{t}:ℝ)| ≤ (Z.upper:ℝ)) ∧",
           f"    (∃ L x : ℝ, (↑{l}:ℝ) ≤ L ∧ L ≤ (↑{u}:ℝ) ∧ Profile.PhysicalRuns L (p.map Profile.Step.toReal) L x ∧",
           f"      |x-L*(↑{t}:ℝ)| = (Z.lower:ℝ)) ∧",
           f"    (Z.upper:ℝ) ≤ (Z.lower:ℝ)+(↑{t}:ℝ)*(1-(↑{t}:ℝ))*((↑{u}:ℝ)-(↑{l}:ℝ))/2^{r['depth']} :=",
           f"  rational_mesh_spec (by norm_num) (by norm_num) (by norm_num) (by norm_num) profile_valid {r['depth']} mesh_numbers",
           f"theorem combined_fraction_sound (L x : ℝ) (hL : (↑{l}:ℝ) ≤ L) (hu : L ≤ (↑{u}:ℝ))",
           f"    (hr : Profile.PhysicalRuns L (p.map Profile.Step.toReal) L x) :",
           f"    |x-L*(↑{t}:ℝ)| ≤ (↑{combined}:ℝ) := by",
           f"  have h1 := fractional_enclosure.1 L x hL hu hr",
           f"  have h2 := Profile.rational_physical_fraction (p := p) (l := {l}) (u := {u}) (t := {t}) (tol := {old}) (J := A)",
           f"    lo_checked (by norm_num) (by decide +kernel) hL hu",
           f"    (fun st hs => (profile_valid_toReal profile_valid st hs).1) hr",
           "  have h := le_min h1 h2",
           f"  have he : min (Z.upper:ℝ) (↑{old}:ℝ) = (↑{combined}:ℝ) := by norm_num [Z,min_def]",
           "  rwa [he] at h",
           "#print axioms cfg_valid","#print axioms profile_binding","#print axioms source_admitted",
           "#print axioms combined_fraction_sound","#print axioms profile_valid","#print axioms lo_checked","#print axioms hi_checked",
           "#print axioms nominal_value","#print axioms nominal_sharp","#print axioms nominal_improvement",
           "#print axioms mesh_numbers","#print axioms fractional_enclosure"]
    if r["fraction_exact_mm"] is not None:
        exact=lean_q(r["fraction_exact_mm"])
        pars=[lean_q(v["residual_mm"]) for v in r["profile"] if v["op"]!="flip"]
        name="x5" if len(pars)==3 else "x7"
        args=" ".join(pars)
        named=" ".join(f"({k} := {v})" for k,v in zip("abcde",pars))
        checks=" ".join("(by norm_num)" for _ in range(len(pars)+3))
        lines += [
            f"theorem special_profile : p = {name}Profile {args} := by decide +kernel",
            f"theorem exact_fraction_value : {name}Error {l} {args} = {exact} := by decide +kernel",
            "theorem exact_fraction_sharp :",
            f"    (∀ L x : ℝ, (↑{l}:ℝ) ≤ L → L ≤ (↑{u}:ℝ) → Profile.PhysicalRuns L (p.map Profile.Step.toReal) L x →",
            f"      |x-L*(4/5)| ≤ (↑{exact}:ℝ)) ∧",
            f"    ∃ x : ℝ, Profile.PhysicalRuns (↑{l}:ℝ) (p.map Profile.Step.toReal) (↑{l}:ℝ) x ∧",
            f"      |x-(↑{l}:ℝ)*(4/5)| = (↑{exact}:ℝ) := by",
            f"  have hc : Profile.checked (Profile.normalize {l} ({name}Profile {args})) ⟨1,1⟩ = some A := by rw [← special_profile]; exact lo_checked",
            f"  have h := rational_{name}_exact (l := {l}) (u := {u}) {named} {checks} hc",
            "  rw [exact_fraction_value, ← special_profile] at h; exact h",
            "#print axioms special_profile","#print axioms exact_fraction_value","#print axioms exact_fraction_sharp"
        ]
    return "\n".join(lines)+"\n"


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate",type=Path)
    g=p.add_mutually_exclusive_group(required=True);g.add_argument("--case",choices=CASES);g.add_argument("--expected-settings",type=Path)
    p.add_argument("--program",nargs="*",choices=OPS)
    p.add_argument("--depth",type=int,default=8)
    p.add_argument("--output",type=Path,required=True)
    p.add_argument("--lean-output",type=Path)
    p.add_argument("--check-report",type=Path,help="verify an existing report instead of producing one")
    a=p.parse_args()
    try:
        cert=load_json(a.certificate)
        expected=CASES[a.case].data() if a.case else load_json(a.expected_settings)
        if a.check_report:
            report=verify(load_json(a.check_report),cert,expected,a.program,a.depth)
        else:
            report=evaluate(cert,expected,a.depth,a.program)
            verify(report,cert,expected,a.program,a.depth)
        a.output.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
        if a.lean_output:a.lean_output.write_text(lean_witness(report))
        print("PASS: exact dimensional replay and rational width mesh; Lean replay required for theorem")
    except (ValueError,TypeError,KeyError,IndexError,ZeroDivisionError) as e:p.exit(1,"REFUSED: "+str(e)+"\n")


if __name__=="__main__":main()
