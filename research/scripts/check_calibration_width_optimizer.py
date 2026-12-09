#!/usr/bin/env python3
"""Independent shortlex graph traversal and exact dimensional/objective replay.

Uses all four transitions (not optional-flip paid-layer construction), a
separate numerator/denominator implementation, reduced integer-pair source
maps, direct dimensional endpoints, and binomial rather than Horner affine
substitution for the sign checks.
"""
from fractions import Fraction as Q
from heapq import heappop, heappush
from itertools import zip_longest
from math import comb

from check_calibration_profiles import parse_settings, reconstruct_layers, transition, require, residual, objective as old_obj
from calibration_width import dimensional_box, step_profile


def pad(a,b):
    return zip_longest(a,b,fillvalue=Q(0))


def plus(a,b):
    return tuple(x+y for x,y in pad(a,b))


def times(a,c):
    return tuple(x*c for x in a)


def move(p,d,op,e):
    if op=="flip":
        return tuple(x-y for x,y in pad(d,p)),d
    if op=="half":
        p=times(p,Q(1,2))
    elif op=="near":
        d=plus(d,p)
    elif op=="far":
        p,d=d,plus(d,p)
    else:
        raise ValueError("unknown source op")
    p=plus(p,(Q(0),)+times(d,e))
    return p,d+(Q(0),)


def reconstruct(s):
    cfg=parse_settings(s.data())
    root=((Q(0),Q(0),Q(1),Q(1),Q(1)),(Q(1),),(Q(1),),(Q(1),),(Q(1),))
    # Heap order is exact shortlex, with all outgoing transitions independently
    # computed. Flip cycles cannot generate new full keys indefinitely.
    heap=[(0,(),root)];seen={}
    while heap:
        _,word,k=heappop(heap)
        if k in seen:
            continue
        seen[k]=word
        (n,c,v,a,b),pl,dl,ph,dh=k
        n,c=int(n),int(c)
        for op in ("far","flip","half","near"):
            y=transition((v,a,b,c),op,n,cfg)
            if y is None:
                continue
            u,lo,hi,pc=y
            ep=residual(op,n,cfg)
            l,h=((ph,dh),(pl,dl)) if op in ("far","flip") else ((pl,dl),(ph,dh))
            pl1,dl1=move(*l,op,-ep);ph1,dh1=move(*h,op,ep)
            key=((Q(n+int(op!="flip")),Q(pc),u,lo,hi),pl1,dl1,ph1,dh1)
            if key not in seen:
                heappush(heap,(len(word)+1,word+(op,),key))
    return seen


def nonnegative(p,a,b):
    for c,k in ((a,Q(1)),(b,Q(-1))):
        # Exact binomial coefficients for p(c+k*x). Leading zero coefficients
        # have no effect on the lower bound.
        coeff=[sum((p[i]*comb(i,j)*c**(i-j)*k**j for i in range(j,len(p))),Q(0))
               for j in range(len(p))]
        v=Q(0)
        for z in reversed(coeff):
            v=z+min(Q(0),(b-a)*v)
        if v>=0:
            return True
    return False


def eval_poly(p,q):
    return sum((c*q**i for i,c in enumerate(p)),Q(0))


def at(k,L):
    _,pl,dl,ph,dh=k
    a,b=eval_poly(dl,1/L),eval_poly(dh,1/L)
    require(a>0 and b>0,"independent denominator")
    return eval_poly(pl,1/L)/a,eval_poly(ph,1/L)/b


def fraction(k,s,t,boxes):
    (n,p,v,lo,hi),pl,dl,ph,dh=k
    l,u=s.length_lo_mm,s.length_hi_mm
    (a,b),(c,d)=boxes
    m=max(l*max(abs(t-a),abs(t-b)),u*max(abs(t-c),abs(t-d)))
    low=plus(plus((Q(0),)+times(dl,m),times(dl,-t)),pl)
    high=plus(plus((Q(0),)+times(dh,m),times(dh,t)),times(ph,-1))
    if nonnegative(low,1/u,1/l) and nonnegative(high,1/u,1/l):
        return m,m
    return m,min(u*max(abs(t-lo),abs(t-hi)),m+t*(1-t)*(u-l))


def independent(s,states,vals):
    seen=reconstruct(s)
    want={x.key():x.word for x in states}
    require(seen==want,"independent graph closure/canonical state mismatch")
    cfg=parse_settings(s.data())
    # Independently compare the full conservative projection, not just counts.
    levels={n:layer for n,layer in reconstruct_layers(cfg)}
    projected={}
    for k,w in seen.items():
        (n,p,v,a,b),*_=k
        key=(int(n),(v,a,b,int(p)))
        if key not in projected or (len(w),w)<(len(projected[key]),projected[key]):
            projected[key]=w
    require(projected=={(n,k):w for n,layer in levels.items() for k,w in layer.items()},
            "conservative key projection/shortlex disagreement")
    l,u=s.length_lo_mm,s.length_hi_mm
    for k,w in seen.items():
        n,p,v,a,b=k[0]
        profile,paid,paper=step_profile(s,w)
        require((paid,paper)==(n,p),"source budget mismatch")
        boxes=tuple(tuple(x/L for x in dimensional_box(profile,L)) for L in (l,u))
        require(boxes[0]==(a,b) and boxes==(at(k,l),at(k,u)),"symbolic/dimensional endpoint disagreement")
        # A non-endpoint control catches substitution with matching band endpoints.
        m=(l+u)/2
        require(at(k,m)==tuple(x/m for x in dimensional_box(profile,m)),"symbolic interior disagreement")
        er=fraction(k,s,v,boxes)
        if s.target_kind=="actual_fraction":
            tr=fraction(k,s,s.target,boxes)
        else:
            d=s.fixed_target_mm
            tv=max(d-l*boxes[0][0],u*boxes[1][1]-d)
            tr=(tv,tv)
        prefix=old_obj((v,a,b,p),n,cfg)[:3]
        require(vals[k]==(prefix+(er[0],tr[0]),prefix+(er[1],tr[1])),
                "independent objective enclosure mismatch")
    return seen
