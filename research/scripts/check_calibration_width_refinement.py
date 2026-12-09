#!/usr/bin/env python3
"""Independent refinement verification via literal dimensional trajectories.

Uses the previous independent graph traversal, ordinary polynomial evaluation,
binomial substitutions and direct dimensional boxes. No import of the
refinement producer. Guard against false cover/acceptance claims even when
actual objective vectors cannot be represented by rational numbers.
"""
from fractions import Fraction as Q

from calibration_width import dimensional_box, step_profile
from check_calibration_profiles import parse_settings, reconstruct_layers, require, objective as old_obj
from check_calibration_width_optimizer import reconstruct, at, plus, times, nonnegative, fraction


def sign(k,t,m,depth,l,u):
    _,pl,dl,ph,dh=k
    p=plus(plus((Q(0),)+times(dl,m),times(dl,-t)),pl)
    q=plus(plus((Q(0),)+times(dh,m),times(dh,t)),times(ph,-1))
    # The worklist independently recurses in physical widths; harmonic cuts
    # are arithmetic midpoints in inverse width.
    pending=[(l,u,depth)]
    while pending:
        a,b,n=pending.pop()
        if nonnegative(p,1/b,1/a) and nonnegative(q,1/b,1/a):
            continue
        if n==0:
            return False
        c=2*a*b/(a+b)
        pending.extend(((a,c,n-1),(c,b,n-1)))
    return True


def refine(k,s,t,depth,dim):
    l,u=s.length_lo_mm,s.length_hi_mm
    n=2**depth
    sample=[max(abs(a-L*t),abs(b-L*t)) for L,(a,b) in dim]
    boxes=tuple(tuple(d/L for d in v) for L,v in (dim[0],dim[-1]))
    lo,hi=fraction(k,s,t,boxes)
    for i in range(1,depth+1):
        if lo==hi:
            break
        w=n//2**i
        # Join cell enclosures independently instead of using the producer's
        # single max formula.
        cells=[(max(sample[j],sample[j+w]),t*(1-t)*(dim[j+w][0]-dim[j][0]))
               for j in range(0,n,w)]
        lo=max(lo,max(a for a,_ in cells))
        hi=min(hi,max(a+b for a,b in cells))
        if sign(k,t,lo,i,l,u):
            hi=lo
    require(max(sample)<=lo<=hi,"independent sample/refinement order")
    return max(sample),lo,hi


def le(a,b):
    return all(x<=y for x,y in zip(a,b))


def word_key(w):
    return len(w),w


def rank(o,w):
    return o[0],o[1],o[4],o[2],o[3],word_key(w)


def independent(s,depth,states,vals,front,covers,exact,decision,chosen):
    seen=reconstruct(s)
    require(seen=={x.key():x.word for x in states},"independent graph/canonical mismatch")
    by_key=set(seen)
    require(set(vals)==by_key and set(covers)==by_key,"omitted row or cover")
    cfg=parse_settings(s.data())
    levels={n:layer for n,layer in reconstruct_layers(cfg)}
    projected={}
    for k,w in seen.items():
        n,p,v,a,b=k[0]; key=(int(n),(v,a,b,int(p)))
        if key not in projected or word_key(w)<word_key(projected[key]):
            projected[key]=w
    require(projected=={(n,k):w for n,layer in levels.items() for k,w in layer.items()},
            "old state projection mismatch")
    l,u=s.length_lo_mm,s.length_hi_mm
    for k,w in seen.items():
        n,p,v,a,b=k[0]
        profile,paid,paper=step_profile(s,w)
        require((n,p)==(paid,paper),"independent budget mismatch")
        points={l+(u-l)*i/2**depth for i in range(2**depth+1)}
        # A fixed-width singleton has repeated mesh points; preserve the
        # repeated indices when joining cells.
        dim=[(L,dimensional_box(profile,L)) for L in
             [l+(u-l)*i/2**depth for i in range(2**depth+1)]]
        require(all(at(k,L)==tuple(d/L for d in box) for L,box in dim),
                "symbolic/dimensional sample mismatch")
        mid=(l+u)/2
        if mid not in points:
            require(at(k,mid)==tuple(d/mid for d in dimensional_box(profile,mid)),
                    "symbolic/dimensional interior mismatch")
        require(tuple(d/l for d in dim[0][1])==(a,b),"lower-width projection mismatch")
        residual=refine(k,s,v,depth,dim)
        if s.target_kind=="actual_fraction":
            total=refine(k,s,s.target,depth,dim)
        else:
            t=max(s.fixed_target_mm-dim[0][1][0],dim[-1][1][1]-s.fixed_target_mm)
            total=t,t,t
        prefix=old_obj((v,a,b,p),n,cfg)[:3]
        require(vals[k]==tuple(prefix+(r,t) for r,t in zip(residual,total)),
                "independent objective/sample/enclosure mismatch")
    f=[a.key() for a in front]
    require(len(f)==len(set(f)) and all(k in seen and seen[k]==a.word for k,a in zip(f,front)),
            "duplicate or noncanonical retained witness")
    require(f==sorted(f,key=lambda k:rank(vals[k][2],seen[k])),"retained rank order")
    def covers_row(a,r):
        return a==r or (le(vals[a][2],vals[r][0]) and
            (vals[a][2]!=vals[r][0] or word_key(seen[a])<=word_key(seen[r])))
    for k,i in covers.items():
        require(type(i) is int and 0<=i<len(f) and covers_row(f[i],k),"invalid cover")
    require(exact==(all(vals[k][1]==vals[k][2] for k in f) and
                    all(not le(vals[a][2],vals[b][2]) for a in f for b in f if a!=b)),
            "false exact-frontier gate")
    tol=s.tolerance_mm
    def eligible(c):
        return vals[c][2][-1]<=tol and all(vals[a][0][-1]>tol or c==a or
            rank(vals[c][2],seen[c])<=rank(vals[a][0],seen[a]) for a in f)
    eligible_keys=[c for c in f if eligible(c)]
    if eligible_keys:
        require(decision=="chosen" and chosen is not None and chosen.key()==eligible_keys[0]
                and chosen.word==seen[eligible_keys[0]],"false chosen/optimality gate")
    elif all(vals[a][0][-1]>tol for a in f):
        require(decision=="refused" and chosen is None,"false refusal gate")
    else:
        require(decision=="unresolved" and chosen is None,"unresolved cannot assert decision")
    return seen
