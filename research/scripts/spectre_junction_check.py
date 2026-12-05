#!/usr/bin/env python3
"""Exact independent replay of the D3.3b ribbon/star/collar construction.

All geometry uses Fraction coordinates in the (1,w) basis, w^2=w-1.
The signed data are the independent Fig. 4.2 transcription already checked
against Lean by spectre_ports_check.py. No floating point or external solver.
A static layer-state certificate is NOT a continuous folding motion.
"""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, permutations, product
import json
from pathlib import Path

from spectre_ports_check import KINDS, POSES, TILES, ROOTS, label, match, require, solve_patch, balanced

# Exact normal width is sqrt(3) times H in ordinary Euclidean units.
R = F(1, 16)
TRIM = R / 2
H = F(1, 256)
ROOTS = [tuple(map(F, r)) for r in ROOTS]
LABELS = [k+s for k in KINDS[:7] for s in ("-", "+")] + ["h"]
FAN_RANKS = (0,5,4,3,2,1)
Y_RANKS = (0,33,32,17,16,1)
ARM_GROUP = {0:0, 2:2, 4:1}


def rev_label(l):
    return l if l == "h" else l[0] + ("+" if l[-1] == "-" else "-")


def neutral(l):
    if l == "h":
        return (64,)
    a = KINDS.index(l[0])+1
    return tuple(64 + j*a for j in
                 ((-5,-3,-1,0,2,3,4) if l[-1]=="-" else (-4,-3,-2,0,1,3,5)))


def rev_ports(w,d):
    return tuple(d-n for n in reversed(w))


def fold_x(w,x):
    # Independently evaluate the affine coefficient formula.
    return (-1)**len(w)*x + 2*sum((-1)**i*p for i,p in enumerate(w))


def between(a,b,c):
    return min(a,c)<b<max(a,c)


def noncross(a,b):
    return between(a[0],b[0],a[1]) == between(a[0],b[1],a[1])


def up(i,b):
    return b if i%2==0 else not b


def rank(i,b):
    return 2*i + (0 if up(i,b) else 1)


def mv(u,a,b):
    return b<a if u else a<b


def ribbon_check(w,d):
    require(tuple(sorted(set(w)))==w and 0<w[0]<w[-1]+1<=d, "strict interior profile")
    cuts=(0,)+w+(d,)
    faces=list(product(range(len(w)+1),(True,False)))
    ranges=[tuple(sorted((fold_x(w[:i],cuts[i]),fold_x(w[:i],cuts[i+1]))))
            for i in range(len(w)+1)]
    v=[(i,b,fold_x(w[:i],p),(rank(i,b),rank(i+1,b)))
       for i,p in enumerate(w) for b in (True,False)]
    s=[(rank(i,True),rank(i,False)) for i in range(len(w)+1)]
    require(len(set(rank(*f) for f in faces))==len(faces),"distinct ranks")
    for i,p in enumerate(w):
        require(fold_x(w[:i],p)==fold_x(w[:i+1],p),"shared crease images")
        signs=(mv(up(i,True),*s[i]),mv(up(i,True),rank(i,True),rank(i+1,True)),
               mv(up(i+1,True),*s[i+1]),mv(up(i,False),rank(i,False),rank(i+1,False)))
        require(sum(signs)==1 and not signs[0] and not signs[2],"orthogonal crossing M/V")
    checks=coincident=0
    for arc in s:
        require(not any(between(arc[0],rank(*f),arc[1]) for f in faces), "seam piercing")
    for (i,b,x,arc) in v:
        for j,c in faces:
            checks+=1
            lo,hi=ranges[j]
            require(not (lo<x<hi and between(arc[0],rank(j,c),arc[1])),"vertical piercing")
        for j,sa in enumerate(s):
            if j not in (i,i+1):
                require(noncross(arc,sa),"unrelated seam crossing")
    for a,b in combinations(v,2):
        if a[2]==b[2]:
            coincident+=1
            require(noncross(a[3],b[3]),"coincident vertical creases interleave")
    require(all(noncross(a,b) for a,b in combinations(s,2)),"seam arcs interleave")
    return checks,coincident


def fan_mv(l,k):
    return mv((k-1)%6%2==0,l[(k-1)%6],l[k])


def fan_noncross(l):
    return all(noncross((l[(i-1)%6],l[i]),(l[(j-1)%6],l[j]))
               for i,j in combinations(range(6),2) if i%2==j%2)


def fan_checks():
    valid=[l for l in permutations(range(6)) if fan_noncross(l)]
    require(len(valid)==48,"fan rank classification")
    assignments={tuple(fan_mv(l,k) for k in range(6)) for l in valid}
    require(len(assignments)==30 and {sum(a) for a in assignments}=={2,4},
            "fan Maekawa classification")
    seamtypes={a[::2] for a in assignments}
    require(len(seamtypes)==8,"all seam sign assignments")
    require(fan_noncross(Y_RANKS) and not any(fan_mv(Y_RANKS,k) for k in (0,2,4)),
            "expanded three-arm corner ranks")
    for k in range(6):
        # Compare literal reflection and affine sector matrices on a basis.
        for p in ((F(1),F(0)),(F(0),F(1)),(F(3,7),F(-2,5))):
            require(norm2(fan_map(k,p))==norm2(p),"corner isometry")
            require(fan_map(k,p)==fan_map((k-1)%6,hex_reflect(k,p)),"corner reflection recurrence")
            z=p
            for j in range(6):
                z=hex_reflect(j,z)
            require(z==p,"six-ray reflection closure")
        require(fan_map(k,ROOTS[k])==((F(1),F(0)) if k%2==0 else (F(0),F(1))),
                "exact sector ray map")
        require(fan_map(k,ROOTS[(k+1)%6])==((F(0),F(1)) if k%2==0 else (F(1),F(0))),
                "exact sector second ray map")
    return {"orders_examined":720,"valid_orders":len(valid),"mv_assignments":len(assignments),
            "seam_assignments":len(seamtypes)}


def transport(p,profile,d):
    sign,dx=1,0
    for k in range(6):
        w=profile(label(p,k))
        dx+=sign*fold_x(w,d)
        sign*=(-1)**(len(w)+1)
    return sign,dx


def table_checks():
    old=[transport(p,balanced,64) for p in POSES]
    require(all(t!=(1,0) for t in old),"legacy obstruction")
    require(all(transport(p,neutral,128)==(1,0) for p in POSES),"neutral holonomy")
    oldtable={TILES[t]:transport((t,0),balanced,64) for t in range(9)}
    require(list(oldtable.values())==[(1,-8),(1,16),(-1,96),(1,80),(-1,56),
                                      (1,40),(1,56),(-1,56),(-1,16)],"holonomy table")
    words={tuple(neutral(label(p,k)) for k in range(6)) for p in POSES}
    require(len(words)==54,"neutral decode")
    require(not any(tuple(rev_ports(x,128) for x in w[::-1]) in words for w in words),
            "neutral mirror acceptance")
    pairs=accepted=0
    for p,q,k in product(POSES,POSES,range(6)):
        a,b=label(p,k),label(q,(k+3)%6)
        m=match(a,b)
        require(m==(neutral(a)==rev_ports(neutral(b),128)),"neutral table compatibility")
        pairs+=1
        accepted+=int(m)
    local={}
    for l in LABELS:
        w=neutral(l)
        require(64 in w and sum(w)==64*len(w) and len(w)%2==1,"neutral balance")
        require(fold_x(w,128)==0 and fold_x(w,11)==117,"neutral full affine reflection")
        require(rev_ports(w,128)==neutral(rev_label(l)),"reverse signature")
        v=neutral(rev_label(l))
        for i in range(len(w)+1):
            for x in (F(0),F(1),F(128)):
                require(fold_x(w[:i],x)==fold_x(v[:len(w)-i],128-x),"reversal band map")
        local[l]={"old":ribbon_check(balanced(l),64),"new":ribbon_check(w,128)}
    # Adversarial controls: a constant within-block permutation interleaves
    # the two vertical folds; a non-neutral mark perturbation changes transport.
    require(not noncross((0,2),(1,3)),"constant block order must fail")
    bad=list(neutral("a-")); bad[0]+=1
    require(fold_x(bad,128)!=0,"changed port must break neutral transport")
    small=0
    for n in (3,5):
        for xs in combinations(range(-8,9),n):
            if 0 in xs and sum(xs)==0 and sum((-1)**i*x for i,x in enumerate(xs))==0:
                small+=1
                require(xs==tuple(-x for x in xs[::-1]),"short neutral directional word")
    return {"legacy_standard_holonomy_sign_step_in_64ths":oldtable,
            "legacy_oriented_failures":len(old),
            "legacy_sign_failures":sum(s==-1 for s,d in old),
            "neutral_oriented_closed":len(words),"pair_checks":pairs,"pair_accepted":accepted,
            "mirror_rejections":len(words),"local_ribbon_profiles":len(local),
            "ribbon_piercing_checks":sum(sum(v[0] for v in x.values()) for x in local.values()),
            "coincident_vertical_arc_checks":sum(sum(v[1] for v in x.values()) for x in local.values()),
            "short_symmetric_controls":small}


def legal_outgoing_triples():
    """Three pairwise-legal cells meeting at a carrier corner, not asserting
    every such local arrangement extends to an infinite Spectre tiling."""
    triples=set()
    count=0
    for p,k in product(POSES,range(6)):
        for q in POSES:
            if not match(label(p,k),label(q,(k+3)%6)):
                continue
            for r in POSES:
                if not match(label(p,(k-1)%6),label(r,(k+2)%6)):
                    continue
                if not match(label(q,(k+4)%6),label(r,(k+1)%6)):
                    continue
                count+=1
                # CCW outward seam rays: current side, reversed previous
                # side, third side from the cell across the current side.
                triples.add((label(p,k),rev_label(label(p,(k-1)%6)),label(q,(k+4)%6)))
    require(count==2934 and len(triples)==37,"source triple enumeration")
    return count, sorted(triples)


# ----- Exact plane geometry in Q(w) -----

def add(a,b): return a[0]+b[0],a[1]+b[1]
def sub(a,b): return a[0]-b[0],a[1]-b[1]
def scale(t,a): return t*a[0],t*a[1]
def cross(a,b): return a[0]*b[1]-a[1]*b[0]
def norm2(a): return a[0]**2+a[0]*a[1]+a[1]**2


def zmul(a,b):
    x,y=a; u,v=b
    return x*u-y*v,x*v+y*u+y*v


def normal(u): return (-u[0]-2*u[1],2*u[0]+u[1])


def fan_map(k,p):
    x,y=p
    return ((x,y),(-x,x+y),(y,-x-y),(-y,-x),(-x-y,x),(x+y,-y))[k]


def hex_reflect(k,p):
    x,y=p
    return ((x+y,-y),(-x,x+y),(-y,-x))[k%3]


def fold_frame(x,y):
    return x-y,2*y


def area2(poly):
    return sum(cross(a,b) for a,b in zip(poly,poly[1:]+poly[:1])) if len(poly)>=3 else 0


def ccw(poly):
    return poly if area2(poly)>=0 else list(reversed(poly))


def bbox(poly):
    return (min(p[0] for p in poly),max(p[0] for p in poly),
            min(p[1] for p in poly),max(p[1] for p in poly))


def bbox_hit(a,b):
    return max(a[0],b[0])<=min(a[1],b[1]) and max(a[2],b[2])<=min(a[3],b[3])


def unique_cycle(p):
    q=[]
    for x in p:
        if not q or x!=q[-1]:
            q.append(x)
    if len(q)>1 and q[0]==q[-1]:
        q.pop()
    return q


def clip(subject, clipper):
    """Closed convex polygon intersection, including segment/point contact."""
    p=list(subject)
    c=ccw(list(clipper))
    for a,b in zip(c,c[1:]+c[:1]):
        if not p:
            break
        v=sub(b,a)
        out=[]
        for x,y in zip(p,p[1:]+p[:1]):
            fx=cross(v,sub(x,a)); fy=cross(v,sub(y,a))
            if (fx>=0)!=(fy>=0):
                out.append(add(x,scale(fx/(fx-fy),sub(y,x))))
            if fy>=0:
                out.append(y)
        p=unique_cycle(out)
    return p


def line_interior_hit(a,b,poly):
    """Witness an open part of segment ab in the strict convex interior."""
    lo,hi=F(0),F(1)
    p=ccw(list(poly))
    for u,v in zip(p,p[1:]+p[:1]):
        e=sub(v,u)
        f0=cross(e,sub(a,u)); f1=cross(e,sub(b,u))
        step=f1-f0
        if not step:
            if f0<=0:
                return None
            continue
        if step>0:
            lo=max(lo,-f0/step)
        else:
            hi=min(hi,-f0/step)
        if lo>=hi:
            return None
    if lo>=hi:
        return None
    t=(lo+hi)/2
    if not 0<t<1:
        return None
    x=add(a,scale(t,sub(b,a)))
    return x if all(cross(sub(v,u),sub(x,u))>0 for u,v in zip(p,p[1:]+p[:1])) else None


def collinear_overlap(a,b,c,d):
    u=sub(b,a)
    if cross(u,sub(c,a)) or cross(u,sub(d,a)):
        return False
    axis=0 if u[0] else 1
    return max(min(a[axis],b[axis]),min(c[axis],d[axis])) < min(
        max(a[axis],b[axis]),max(c[axis],d[axis]))


def proper_cross(a,b,c,d):
    u=sub(b,a);v=sub(d,c)
    det=cross(u,v)
    if det==0:
        return False
    w=sub(c,a)
    return 0<cross(w,v)/det<1 and 0<cross(w,u)/det<1


@dataclass(frozen=True)
class Affine:
    origin: tuple
    x: tuple
    y: tuple
    def __call__(self,p):
        return add(self.origin,add(scale(p[0],self.x),scale(p[1],self.y)))

    @classmethod
    def of(cls,f):
        z=f((F(0),F(0)))
        a=cls(z,sub(f((F(1),F(0))),z),sub(f((F(0),F(1))),z))
        require(norm2(a.x)==norm2(a.y)==1 and norm2(add(a.x,a.y))==3,"face metric")
        return a


@dataclass
class FacePart:
    key: tuple
    poly: list
    affine: Affine
    image: list
    box: tuple
    image_box: tuple
    layer: int | None = None


@dataclass
class Crease:
    name: str
    faces: tuple
    a: tuple
    b: tuple


@dataclass
class Primitive:
    key: tuple
    poly: list
    faces: list
    creases: list


def make_face(key,poly,f,layer=None):
    a=Affine.of(f)
    image=[a(p) for p in poly]
    require(abs(area2(poly))==abs(area2(image)) and area2(poly)!=0,"area preserving face")
    return FacePart(key,poly,a,ccw(image),bbox(poly),bbox(image),layer)


def make_fan(key,v,base,layers=None):
    vs=[add(v,scale(R,ROOTS[(base+i)%6])) for i in range(6)]
    faces=[]
    for i in range(6):
        f=lambda p,i=i:fan_map(i,zmul(ROOTS[-base%6],sub(p,v)))
        ff=make_face((key,i),[v,vs[i],vs[(i+1)%6]],f,None if layers is None else layers[i])
        require(set(ff.image)=={(F(0),F(0)),(R,F(0)),(F(0),R)},"fan exact triangular image")
        faces.append(ff)
    creases=[Crease(f"{key}:ray{k}",((key,(k-1)%6),(key,k)),v,vs[k]) for k in range(6)]
    return Primitive(key,vs,faces,creases)


def make_ribbon(key,A,B,w,block=None):
    u=sub(B,A);n=normal(u)
    require(norm2(u)==1 and cross(u,n)==2,"unit seam frame")
    def pt(x,y):
        return add(A,add(scale(x,u),scale(y,n)))
    def coords(p):
        z=sub(p,A)
        return cross(z,n)/2,cross(u,z)/2
    ps=tuple(F(j,128) for j in w)
    cuts=(TRIM,)+ps+(1-TRIM,)
    require(tuple(sorted(set(cuts)))==cuts,"trim leaves all ports inside")
    faces=[]
    for i,(a,b) in enumerate(zip(cuts,cuts[1:])):
        for top in (True,False):
            low,high=(F(0),H) if top else (-H,F(0))
            poly=[pt(a,low),pt(b,low),pt(b,high),pt(a,high)]
            def f(p,i=i,top=top):
                x,y=coords(p)
                return fold_frame(fold_x(ps[:i],x),y if top else -y)
            layer=None if block is None else 16*block+rank(i,top)
            faces.append(make_face((key,i,top),poly,f,layer))
    creases=[]
    for i,(a,b) in enumerate(zip(cuts,cuts[1:])):
        creases.append(Crease(f"{key}:seam{i}",((key,i,True),(key,i,False)),pt(a,F(0)),pt(b,F(0))))
    for i,p in enumerate(ps):
        for top in (True,False):
            creases.append(Crease(f"{key}:port{i}/{int(top)}",((key,i,top),(key,i+1,top)),
                                  pt(p,F(0)),pt(p,H if top else -H)))
    return Primitive(key,[pt(TRIM,-H),pt(1-TRIM,-H),pt(1-TRIM,H),pt(TRIM,H)],faces,creases)


class UF:
    def __init__(self,keys): self.p={k:k for k in keys}
    def root(self,k):
        while self.p[k]!=k:
            self.p[k]=self.p[self.p[k]]
            k=self.p[k]
        return k
    def merge(self,k,j): self.p[self.root(k)]=self.root(j)


@dataclass
class Assembly:
    primitives: list
    faces: dict
    uf: UF
    joins: int
    overlaps: int


def assemble(prims,expected):
    """Clip actual unfolded polygons. All intended positive-area overlaps
    must identify equal affine maps; no unrelated primitives may touch."""
    faces={f.key:f for p in prims for f in p.faces}
    uf=UF(faces)
    joins=0;overlaps=0
    pboxes={p.key:bbox(p.poly) for p in prims}
    for p,q in combinations(prims,2):
        expect=frozenset((p.key,q.key)) in expected
        inter=clip(p.poly,q.poly) if bbox_hit(pboxes[p.key],pboxes[q.key]) else []
        require(bool(inter)==expect and (not expect or area2(inter)>0),
                f"wrong unfolded primitive intersection {p.key}, {q.key}")
        if expect:
            joins+=1
            merged=0
            for a,b in product(p.faces,q.faces):
                if not bbox_hit(a.box,b.box):
                    continue
                c=clip(a.poly,b.poly)
                if c:
                    require(all(a.affine(x)==b.affine(x) for x in c),"affine disagreement in closed contact")
                if area2(c)>0:
                    require(a.affine==b.affine,"positive overlap is not same physical face map")
                    uf.merge(a.key,b.key);merged+=1;overlaps+=1
            require(merged==2,"expected two terminal-band face identifications")
    require(joins==len(expected),"all intended joins checked")
    for p in prims:
        for c in p.creases:
            a,b=[faces[k].affine for k in c.faces]
            require(a(c.a)==b(c.a) and a(c.b)==b(c.b),"literal crease image gluing")
    return Assembly(prims,faces,uf,joins,overlaps)


def y_layer_order(a):
    ranks={}
    for f in a.faces.values():
        r=a.uf.root(f.key)
        require(f.layer is not None,"unranked Y face")
        require(r not in ranks or ranks[r]==f.layer,"Y face rank disagreement")
        ranks[r]=f.layer
    require(len(set(ranks.values()))==len(ranks),"Y rank collision")
    return ranks


def general_layer_order(a,vertices,edges):
    """Explicit candidate order, NOT a solver for all possible global stacks.
    Choose vertex blocks in lexicographic order; each ribbon runs between
    its endpoint blocks. Internal face blocks are placed at rational ranks
    between the two endpoints."""
    keys={}
    ordered=sorted(vertices)
    index={v:i for i,v in enumerate(ordered)}
    for v in ordered:
        for i in range(6):
            r=a.uf.root((("v",v),i))
            keys[r]=(F(index[v]),0,FAN_RANKS[i],0,0)
    for ei,(A,B,w) in enumerate(edges):
        n=len(w)
        for i in range(1,n):
            for top in (True,False):
                r=a.uf.root((("e",ei),i,top))
                val=F(index[A])+F(i,n)*(index[B]-index[A])
                require(r not in keys,"unexpected interior band gluing")
                keys[r]=(val,1,ei,rank(i,top),int(top))
    require(set(keys)=={a.uf.root(k) for k in a.faces},"all merged faces ranked")
    ranks={k:i for i,k in enumerate(sorted(keys,key=keys.get))}
    # Every local rank comparison is preserved; do not confuse this with
    # passing all non-local penetration constraints.
    for p in a.primitives:
        if p.key[0]=="v":
            local=lambda f:FAN_RANKS[f.key[1]]
        else:
            local=lambda f:rank(f.key[1],f.key[2])
        require(all((local(f)<local(g))==(ranks[a.uf.root(f.key)]<ranks[a.uf.root(g.key)])
                    for f,g in combinations(p.faces,2)), "local stack order not preserved")
    return ranks


def block_layout(a,vertices,edges):
    """Six-face vertex blocks and two-face internal ribbon-band blocks.
    Return face lists in their local sector/within-band order and the
    sequence of blocks along each canonically directed seam."""
    vi={v:i for i,v in enumerate(sorted(vertices))}
    blocks=[]
    for v in sorted(vertices):
        blocks.append([a.uf.root((("v",v),i)) for i in range(6)])
    chains=[]
    for ei,(A,B,w) in enumerate(edges):
        chain=[vi[A]]
        n=len(w)
        for i in range(1,n):
            b=len(blocks)
            top=i%2==0  # the up face has the lower rank in its block
            blocks.append([a.uf.root((("e",ei),i,top)),
                           a.uf.root((("e",ei),i,not top))])
            chain.append(b)
        chain.append(vi[B])
        chains.append(chain)
    allr=[r for b in blocks for r in b]
    require(len(set(allr))==len(allr) and set(allr)=={a.uf.root(k) for k in a.faces},
            "physical faces partition into vertex/inner-band blocks")
    return blocks,chains


def witness_layer_order(a,vertices,edges,witness):
    blocks,chains=block_layout(a,vertices,edges)
    sequence=witness["order"]
    require(sorted(sequence)==list(range(len(blocks))),"not a block permutation")
    where={b:i for i,b in enumerate(sequence)}
    for ch in chains:
        seq=[where[k] for k in ch]
        require(seq==sorted(seq) or seq==sorted(seq,reverse=True),"non-monotone edge blocks")
    fan_ranks=witness["fan_ranks"]
    require(len(fan_ranks)==len(vertices),"missing vertex order")
    orders={}
    for b,faces in enumerate(blocks):
        local=fan_ranks[b] if b<len(vertices) else [0,1]
        require(sorted(local)==list(range(len(faces))),"bad local rank permutation")
        if b<len(vertices):
            require(fan_noncross(local) and not any(fan_mv(local,k) for k in (0,2,4)),
                    "corner is not an all-valley noncrossing stack")
        for i,f in enumerate(faces):
            orders[f]=8*where[b]+local[i]
    return orders


def validate_local_signs(a,ranks):
    """Derive the M/V signs from the chosen GLOBAL ranks, rather than copying
    the M/V declarations of the standalone local gadgets."""
    for p in a.primitives:
        if p.key[0] in ("v","fan"):
            l=[ranks[a.uf.root((p.key,i))] for i in range(6)]
            signs=[fan_mv(l,k) for k in range(6)]
            require(fan_noncross(l) and sum(signs) in (2,4)
                    and not any(signs[k] for k in (0,2,4)), "global corner layer state")
        else:
            n=len(p.faces)//2
            def r(i,b):return ranks[a.uf.root((p.key,i,b))]
            seam=[mv(up(i,True),r(i,True),r(i,False)) for i in range(n)]
            require(not any(seam),"shared seam valley mismatch")
            for i in range(n-1):
                s=mv(up(i,True),r(i,True),r(i+1,True))
                t=mv(up(i,False),r(i,False),r(i+1,False))
                require(s!=t and noncross((r(i,True),r(i+1,True)),
                                          (r(i,False),r(i+1,False))),"global port layer state")


def as_text(p): return [str(x) for x in p]


def layer_check(a,ranks,stop_first=False):
    """Check all actual crease/face and overlapping crease-pair contacts in
    the static layer model. Arc interleaving is checked for four distinct
    face IDs on positive-length collinear overlaps. Shared-face incidence
    and common endpoint contacts are handled by the local vertex certificates;
    this is not a claim of a rigid motion or of a completely general
    characterization of flat-foldable paper."""
    parts=list(a.faces.values())
    records=[]
    for p in a.primitives:
        for c in p.creases:
            u,v=[a.uf.root(k) for k in c.faces]
            require(u!=v,"crease self-identification")
            aff=a.faces[c.faces[0]].affine
            x,y=aff(c.a),aff(c.b)
            rec=(c,x,y,u,v,ranks[u],ranks[v],bbox([x,y]))
            records.append(rec)
    tests=0;combos=0;shared=0;violations=[]
    for rec in records:
        c,x,y,u,v,l,h,box=rec
        for f in parts:
            s=a.uf.root(f.key)
            if s in (u,v) or not between(l,ranks[s],h) or not bbox_hit(box,f.image_box):
                continue
            tests+=1
            hit=line_interior_hit(x,y,f.image)
            if hit is not None:
                violations.append({"kind":"piercing","crease":c.name,"face":repr(f.key),
                                   "rank_pair":[l,h],"third_rank":ranks[s],"point":as_text(hit)})
                if stop_first:
                    return {"pass":False,"witness":violations[0],"tests":tests}
    for p,q in combinations(records,2):
        c,x,y,u,v,l,h,bo=p
        d,s,t,i,j,m,n,bq=q
        if not bbox_hit(bo,bq):
            continue
        if proper_cross(x,y,s,t):
            violations.append({"kind":"proper_folded_crease_cross","creases":[c.name,d.name]})
        if collinear_overlap(x,y,s,t):
            if len({u,v,i,j})<4:
                shared+=1
                continue
            combos+=1
            if not noncross((l,h),(m,n)):
                violations.append({"kind":"interleaved_coincident_arcs","creases":[c.name,d.name],
                                   "ranks":[l,h,m,n]})
        if stop_first and violations:
            return {"pass":False,"witness":violations[0],"tests":tests}
    return {"pass":not violations,"witness":violations[0] if violations else None,
            "tests":tests,"collinear_arc_checks":combos,"incidence_contacts":shared,
            "crease_segments":len(records),"merged_faces":len(ranks)}


def y_trial(ls):
    fan=make_fan(("fan",0),(F(0),F(0)),0,Y_RANKS)
    prims=[fan]
    expected=set()
    for k,l in zip((0,2,4),ls):
        eid=("arm",k)
        prims.append(make_ribbon(eid,(F(0),F(0)),ROOTS[k],neutral(l),ARM_GROUP[k]))
        expected.add(frozenset((fan.key,eid)))
    a=assemble(prims,expected)
    rr=y_layer_order(a)
    validate_local_signs(a,rr)
    test=layer_check(a,rr)
    require(test["pass"],("Y state failed",ls,test))
    return test


def full_assembly(vertices,edge_map):
    """All seams have two endpoint stars and identical folded origins."""
    edges=sorted((A,B,w) for (A,B),w in edge_map.items())
    prims=[make_fan(("v",v),v,b) for v,b in sorted(vertices.items())]
    expected=set()
    for i,(A,B,w) in enumerate(edges):
        eid=("e",i)
        prims.append(make_ribbon(eid,A,B,w))
        expected.update((frozenset((("v",A),eid)),frozenset((("v",B),eid))))
    return assemble(prims,expected),edges


def two_end_trial(l):
    A=(F(0),F(0));B=(F(1),F(0))
    vs={A:0,B:1}
    a,e=full_assembly(vs,{(A,B):neutral(l)})
    rr=general_layer_order(a,vs,e)
    validate_local_signs(a,rr)
    test=layer_check(a,rr)
    require(test["pass"],("two ended ribbon failed",l,test))
    return test


def carrier_graph(tiles):
    vs={};edges={}
    for (x,y),p in sorted(tiles.items()):
        c=(F(x-y),F(x+2*y))
        corners=[add(c,r) for r in ROOTS]
        for k in range(6):
            a,b=corners[k],corners[(k+1)%6]
            u=sub(b,a)
            dk=ROOTS.index(u)
            for vertex,i in ((a,dk),(b,(dk+3)%6)):
                base=i%2
                require(vertex not in vs or vs[vertex]==base,"carrier ray parity")
                vs[vertex]=base
            w=neutral(label(p,k))
            A,B=sorted((a,b))
            if a!=A: w=rev_ports(w,128)
            require((A,B) not in edges or edges[A,B]==w,"shared physical seam ports disagree")
            edges[A,B]=w
    return vs,edges


def rotated_closed_replay(t,r,source,old_vertices,old_edges,old_ranks):
    """Rotate the actual unfolded polygons, transport their physical
    face ranks, and compare to a separately built oriented carrier.
    Canonical edge reversal and fan reindexing are both exercised."""
    vertices,em=carrier_graph({(0,0):(t,r)})
    target,edges=full_assembly(vertices,em)
    eidx={(A,B):i for i,(A,B,w) in enumerate(edges)}
    def rot(p):return zmul(ROOTS[r],p)
    ranks={}; seen=set()
    for f in source.faces.values():
        key=f.key
        if key[0][0]=="v":
            v=key[0][1];q=rot(v)
            j=(old_vertices[v]+key[1]+r-vertices[q])%6
            nk=(("v",q),j)
        else:
            ei=key[0][1];i,top=key[1:]
            A,B,w=old_edges[ei];aa,bb=rot(A),rot(B)
            x,y=sorted((aa,bb))
            ne=eidx[x,y]
            if aa!=x:i,top=len(w)-i,not top
            nk=(("e",ne),i,top)
        require(nk not in seen,"rotated face identification collision")
        seen.add(nk)
        g=target.faces[nk]
        require({rot(v) for v in f.poly}==set(g.poly),"rotated physical polygon mismatch")
        require(all(f.affine(v)==g.affine(rot(v)) for v in f.poly),"rotated folded image mismatch")
        nr=target.uf.root(nk);rank0=old_ranks[source.uf.root(key)]
        require(nr not in ranks or ranks[nr]==rank0,"rotated shared face rank mismatch")
        ranks[nr]=rank0
    require(seen==set(target.faces),"rotation omits a physical face")
    validate_local_signs(target,ranks)
    cert=layer_check(target,ranks)
    require(cert["pass"],"rotated exact collar witness")
    return cert


def pair_tripod_check():
    """Source-bound obstruction to a whole-vertex-block total stack for the
    legal Gamma--Theta(1) pair. No monotonicity of the band order is used."""
    tiles={(0,0):(0,0),(1,0):(2,1)}
    require(match(label((0,0),0),label((2,1),3)),"pair source matching")
    vs,em=carrier_graph(tiles)
    a,edges=full_assembly(vs,em)
    vertices=sorted(vs); vi={v:i for i,v in enumerate(vertices)}
    reach=[0]*len(vertices); terminal=[None]*len(vertices)
    peak={}; edge_id={}
    for ei,(A,B,w) in enumerate(edges):
        u,v=vi[A],vi[B]
        for i,length,band in ((u,w[0],0),(v,128-w[-1],len(w))):
            if length>reach[i]:
                reach[i]=length
                terminal[i]=a.faces[(("e",ei),band,True)]
        peak[u,v]=max(fold_x(w[:i],p) for i,p in enumerate(w))
        edge_id[u,v]=ei
    require(reach==[59,60,52,59,56,56,54,64,56,64],"pair reach source table")
    core=[(1,3,7),(1,3,9),(3,4,1),(3,4,9),(3,6,1),(3,6,7),
          (4,7,1),(4,7,9),(6,8,1),(6,8,7),(8,9,1),(8,9,7)]
    covered=0; witness=[]
    primitives={p.key:p for p in a.primitives}
    for u,v,z in core:
        require(z not in (u,v) and reach[z]>peak[u,v],"invalid tripod inequality")
        f=terminal[z]; e=primitives[("e",edge_id[u,v])]
        checks=[]
        for c in e.creases:
            # A single consistent path of upper-band faces along the seam.
            if ":port" not in c.name or not c.name.endswith("/1"):
                continue
            require(a.uf.root(f.key) not in [a.uf.root(t) for t in c.faces],
                    "covering vertex face equals a ribbon path face")
            af=a.faces[c.faces[0]].affine
            x,y=af(c.a),af(c.b)
            hit=line_interior_hit(x,y,f.image)
            require(hit is not None,"third face does not cover a literal port crease")
            covered+=1
            checks.append(as_text(hit))
        witness.append({"edge":[u,v],"avoiding_vertex":z,
                        "edge_peak":peak[u,v],"vertex_reach":reach[z],"covered_points":checks})
    cv=sorted(set(x for t in core for x in t))
    def has_order(cs):
        for perm in permutations(range(len(cv))):
            rr=dict(zip(cv,perm))
            if all(not between(rr[u],rr[z],rr[v]) for u,v,z in cs):
                return True
        return False
    require(not has_order(core),"tripod order accepted")
    require(all(has_order(core[:i]+core[i+1:]) for i in range(len(core))),
            "core deletion controls")
    return {"pair":[["Γ",0],["Θ",1]],"vertices":len(vertices),
            "core_vertices":len(cv),"core_relations":len(core),
            "normalised_vertex_orders_checked":5040,
            "accepted_core_orders":0,"literal_covered_port_segments":covered,
            "each_core_deletion_satisfiable":True,"relations":witness}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--out",type=Path)
    parser.add_argument("--patch-radius",type=int,choices=[0,1,2],default=1)
    args=parser.parse_args()
    results={"scope":"static local folded patches and affine collar geometry; no full-sheet global layer claim",
             "alphabet":table_checks(),"fan":fan_checks()}
    instances,triples=legal_outgoing_triples()
    yt=[y_trial(ls) for ls in triples]
    results["three_arm"]={"pairwise_legal_oriented_instances":instances,"distinct_triples":len(triples),
                          "all_static_layer_checks_passed":True,
                          "piercing_tests":sum(t["tests"] for t in yt),
                          "collinear_arc_tests":sum(t["collinear_arc_checks"] for t in yt)}
    tw=[two_end_trial(l) for l in LABELS]
    results["two_ended"]={"profiles":len(tw),"all_static_layer_checks_passed":True,
                          "piercing_tests":sum(t["tests"] for t in tw),
                          "collinear_arc_tests":sum(t["collinear_arc_checks"] for t in tw)}
    # A closed cycle: an explicit local-order-compatible candidate is
    # adversarially checked. Failure is not an unsatisfiability claim.
    cells=[]
    stored=json.loads((Path(__file__).resolve().parents[1]/"spectre-collar-stacks.json").read_text())
    for i,t in enumerate(TILES):
        vs,em=carrier_graph({(0,0):(i,0)})
        aa,ee=full_assembly(vs,em)
        checks=layer_check(aa,general_layer_order(aa,vs,ee),True)
        require(not checks["pass"],"negative lexicographic stack control changed")
        w=stored["templates"][stored["tile_templates"][t]]
        rr=witness_layer_order(aa,vs,ee,w)
        validate_local_signs(aa,rr)
        certified=layer_check(aa,rr)
        require(certified["pass"],("closed collar witness failed",t,certified))
        rotations=[rotated_closed_replay(i,r,aa,vs,ee,rr) for r in range(1,6)]
        cells.append({"type":t,"affine_collar_joins":aa.joins,"merged_terminal_faces":aa.overlaps,
                      "negative_lexicographic_stack":checks,"verified_static_stack":certified,
                      "additional_rotated_stacks_verified":len(rotations)})
    results["closed_cells"]=cells
    results["pair_tripod"]=pair_tripod_check()
    if args.patch_radius:
        patch=solve_patch(args.patch_radius,0)
        tiles={(x,y):(TILES.index(t),r) for x,y,t,r in patch["witness"]}
        vs,em=carrier_graph(tiles)
        aa,ee=full_assembly(vs,em)
        results["multi_cell_collar"]={"cells":len(tiles),"vertices":len(vs),"seams":len(ee),
                                     "affine_joins":aa.joins,"merged_terminal_faces":aa.overlaps,
                                     "candidate_stack":layer_check(aa,general_layer_order(aa,vs,ee),True)}
    if args.out:
        args.out.write_text(json.dumps(results,indent=2,ensure_ascii=False)+"\n")
    print(json.dumps(results,indent=2,ensure_ascii=False))


if __name__=="__main__":
    main()
