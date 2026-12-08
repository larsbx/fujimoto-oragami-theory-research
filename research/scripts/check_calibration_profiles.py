#!/usr/bin/env python3
"""Independent exact replay of v2 certificates, including canonical witness tie-breaking."""
import argparse
import json
from fractions import Fraction as Q
from pathlib import Path

from check_calibration_certificate import f,inverse_minimum,load_json,require,snapshot

SCHEMA="fujimoto-reference-calibration/v2"
SOURCE="3d7762ff0ee83ca9cdfae310fd4b35374c6c2ada"
MODEL="Fujimoto.Calibration.Profile/v2"
ORDER="paper, count, total_bound_mm, ideal_bound_mm, model_bound_mm, shortest witness, lexicographic witness"
OPS=("half","near","far","flip")
FRACTIONS={"target","nominal_length_mm","length_lo_mm","length_hi_mm","tolerance_mm"}
PROFILES={"half_profile_mm","division_profile_mm"}
INTEGERS={"count_budget","paper_budget","division_cost","half_cost"}


def q(s):
    require(type(s) is str,"canonical rational string required");v=Q(s)
    require(str(v)==s,"noncanonical rational");return v


def parse_settings(raw):
    require(type(raw) is dict and set(raw)==FRACTIONS|PROFILES|INTEGERS|{"target_kind"},"settings fields")
    s={k:q(raw[k]) for k in FRACTIONS}
    for k in INTEGERS:
        require(type(raw[k]) is int,"integer setting required");s[k]=raw[k]
    require(raw["target_kind"] in ("actual_fraction","nominal_distance"),"target kind");s["target_kind"]=raw["target_kind"]
    require(0<=s["target"]<=1 and 0<s["length_lo_mm"]<=s["nominal_length_mm"]<=s["length_hi_mm"],"domain or width band")
    require(s["tolerance_mm"]>=0,"negative tolerance")
    require(0<=s["count_budget"]<=8 and 0<=s["paper_budget"]<=24,"count/paper budget")
    require(1<=s["half_cost"]<=24 and 1<=s["division_cost"]<=24,"paid weights")
    for k in PROFILES:
        require(type(raw[k]) is list and len(raw[k])==s["count_budget"],"profile length")
        s[k]=[q(x) for x in raw[k]]
        require(all(x>=0 for x in s[k]),"negative profile entry")
    return s


def residual(op,n,s):
    if op=="flip":return Q(0)
    require(n<s["count_budget"],"paid depth exhausted")
    return s["half_profile_mm" if op=="half" else "division_profile_mm"][n]


def transition(state,op,n,s):
    v,a,b,paper=state
    require(0<=a<=v<=b<=1 and op in OPS,"illegal input")
    if op!="flip" and n==s["count_budget"]:return None
    paper+={"half":s["half_cost"],"near":s["division_cost"],"far":s["division_cost"],"flip":0}[op]
    if paper>s["paper_budget"]:return None
    err=residual(op,n,s)/s["length_lo_mm"]
    # Reduced integer-pair maps; min/max rather than producer endpoint orientation.
    x,y=f(op,a),f(op,b)
    a,b,v=min(x,y)-err,max(x,y)+err,f(op,v)
    return (v,a,b,paper) if 0<=a<=v<=b<=1 else None


def objective(state,n,s):
    v,a,b,p=state;l,u,t=s["length_lo_mm"],s["length_hi_mm"],s["target"]
    if s["target_kind"]=="actual_fraction":
        bias=u*abs(v-t);total=u*max(abs(a-t),abs(b-t))
    else:
        d=t*s["nominal_length_mm"];bias=max(abs(l*v-d),abs(u*v-d));total=max(abs(l*a-d),abs(u*b-d))
    return p,n,bias,u*max(abs(v-a),abs(v-b)),total


def replay_row(r,s):
    w=r["program"];require(type(w) is list and all(type(op) is str and op in OPS for op in w),"program grammar")
    require(len(w)<=2*s["count_budget"]+1,"witness length")
    require(not any(a==b=="flip" for a,b in zip(w,w[1:])),"noncanonical repeated free flip")
    x=(Q(1),Q(1),Q(1),0);n=0;trace=[snapshot(x,n)]
    for op in w:
        mm=residual(op,n,s);x=transition(x,op,n,s);require(x is not None,"illegal prefix or budget")
        n+=int(op!="flip")
        trace.append(dict(snapshot(x,n),op=op,residual_mm=str(mm),residual_normalized=str(mm/s["length_lo_mm"])))
    p,c,b,e,t=objective(x,n,s)
    want=dict(program=w,**snapshot(x,n),ideal_bound_mm=str(b),model_bound_mm=str(e),total_bound_mm=str(t),
              nominal_exact=x[0]==s["target"],ideal_guaranteed_exact=b==0,accepted=t<=s["tolerance_mm"],trace=trace)
    require(json.dumps(want,sort_keys=True)==json.dumps(r,sort_keys=True),"trace or objective substitution")
    return p,c,b,e,t


def rank(o,w):
    p,c,b,e,t=o;return p,c,t,b,e,len(w),tuple(w)


def reconstruct_layers(s):
    """Independent exact state maps, retaining the shortest/lexical witness."""
    layer={(Q(1),Q(1),Q(1),0):(),(Q(0),Q(0),Q(0),0):("flip",)}
    for n in range(s["count_budget"]+1):
        yield n,layer
        if n==s["count_budget"]:break
        paid={}
        def insert(dest,state,word):
            if state not in dest or (len(word),word)<(len(dest[state]),dest[state]):dest[state]=word
        for x,w in layer.items():
            for op in ("far","near","half"):
                r=transition(x,op,n,s)
                if r is not None:insert(paid,r,w+(op,))
        nxt=dict(paid)
        for (v,a,b,p),w in paid.items():insert(nxt,(1-v,1-b,1-a,p),w+("flip",))
        layer=nxt


def reconstruct(s):
    frontier={};counts=[]
    for n,layer in reconstruct_layers(s):
        counts.append(len(layer))
        for x,w in layer.items():
            o=objective(x,n,s)
            if o in frontier:
                if rank(o,w)<rank(o,frontier[o]):frontier[o]=w
                continue
            if any(all(a<=b for a,b in zip(k,o)) for k in frontier):continue
            frontier={k:v for k,v in frontier.items() if not all(a<=b for a,b in zip(o,k))}
            frontier[o]=w
    return counts,frontier


def check(c,full=True):
    require(type(c) is dict and set(c)=={"schema","source_base","model","settings","selection_order","states_by_paid_level","ideal_count_oracle","pareto","selected","status","ideal_width_floor_mm"},"certificate fields")
    require((c["schema"],c["source_base"],c["model"],c["selection_order"])==(SCHEMA,SOURCE,MODEL,ORDER),"source/model/schema/rank")
    s=parse_settings(c["settings"]);rows=c["pareto"];expected_floor=Q(0)
    if s["target_kind"]=="nominal_distance":
        a,b=s["length_lo_mm"],s["length_hi_mm"];expected_floor=s["target"]*s["nominal_length_mm"]*(b-a)/(b+a)
    require(q(c["ideal_width_floor_mm"])==expected_floor,"width floor")
    require(type(rows) is list and rows,"frontier missing")
    objects=[replay_row(r,s) for r in rows]
    require(len(set(objects))==len(objects),"duplicate objective")
    require(not any(a!=b and all(x<=y for x,y in zip(b,a)) for a in objects for b in objects),"dominated witness")
    require(rows==[r for _,r in sorted(zip(objects,rows),key=lambda a:rank(a[0],a[1]["program"]))],"selection rank")
    chosen=next((r for r in rows if r["accepted"]),None)
    require(json.dumps(chosen,sort_keys=True)==json.dumps(c["selected"],sort_keys=True),"selected row substitution")
    require(c["status"]==("within_model_tolerance" if chosen else "no_certificate_within_declared_budgets"),"status")
    o=c["ideal_count_oracle"]
    if s["target"].denominator<=4096:
        require(type(o) is dict and set(o)=={"nominal_fraction_minimum_paid_count","program"},"ideal oracle fields")
        w=o["program"];require(type(w) is list and all(op in OPS for op in w),"oracle grammar")
        v=Q(1)
        for op in w:v=f(op,v)
        n=inverse_minimum(s["target"])
        require(type(o["nominal_fraction_minimum_paid_count"]) is int and v==s["target"] and sum(op!="flip" for op in w)==n and o["nominal_fraction_minimum_paid_count"]==n,"ideal count oracle")
    else:require(o is None,"out-of-scope oracle")
    counts=c["states_by_paid_level"]
    require(type(counts) is list and len(counts)==s["count_budget"]+1 and all(type(n) is int and n>=0 for n in counts),"state counts")
    if full:
        want,frontier=reconstruct(s)
        require(counts==want,"state levels")
        require(frontier=={o:tuple(r["program"]) for o,r in zip(objects,rows)},"incomplete frontier or wrong canonical witness")
    return len(rows),sum(counts)


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("file",type=Path);p.add_argument("--witness-only",action="store_true");a=p.parse_args()
    try:n,states=check(load_json(a.file),not a.witness_only)
    except (ValueError,TypeError,KeyError,ZeroDivisionError,IndexError) as e:p.exit(1,"REFUSED: "+str(e)+"\n")
    print(f"PASS: {n} v2 witnesses; "+("witness-only" if a.witness_only else f"independent full reconstruction of {states} states"))
if __name__=="__main__":main()
