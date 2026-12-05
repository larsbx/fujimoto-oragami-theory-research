#!/usr/bin/env python3
"""Bounded exact search for contiguous vertex/monotone ribbon layer blocks.

The geometric contacts are recomputed by rational polygon/segment clipping
from spectre_junction_check.py. Search finds witnesses; failure within a
budget is NOT a proof of nonfoldability (even exhaustively searching this
restricted block model would not classify arbitrary overlap-dependent orders).
"""
from __future__ import annotations

import argparse
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from pathlib import Path

from spectre_junction_check import (
    TILES, POSES, label, match, require, carrier_graph, full_assembly,
    block_layout, witness_layer_order, validate_local_signs, layer_check,
    bbox, bbox_hit, line_interior_hit, collinear_overlap, proper_cross,
    between, noncross, fan_noncross, fan_mv, fold_x,
)

FAN_OPTIONS = [l for l in permutations(range(6))
               if fan_noncross(l) and not any(fan_mv(l,k) for k in (0,2,4))]


def exact_contacts(a):
    """Deduplicated geometric nonpenetration and collinear arc relations."""
    reps=sorted({a.uf.root(k) for k in a.faces},key=repr)
    idx={r:i for i,r in enumerate(reps)}
    contacts=set(); arcs=set(); segments=[]
    for pp in a.primitives:
        for c in pp.creases:
            u,v=[idx[a.uf.root(k)] for k in c.faces]
            aff=a.faces[c.faces[0]].affine
            x,y=aff(c.a),aff(c.b);box=bbox([x,y])
            segments.append((u,v,x,y,box))
            for f in a.faces.values():
                s=idx[a.uf.root(f.key)]
                if s in (u,v) or not bbox_hit(box,f.image_box):
                    continue
                if line_interior_hit(x,y,f.image) is not None:
                    contacts.add((min(u,v),max(u,v),s))
    for (u,v,x,y,bo),(p,q,z,w,bq) in combinations(segments,2):
        if not bbox_hit(bo,bq):
            continue
        require(not proper_cross(x,y,z,w),"proper folded crease crossing precedes layer search")
        if len({u,v,p,q})==4 and collinear_overlap(x,y,z,w):
            arcs.add(tuple(sorted((tuple(sorted((u,v))),tuple(sorted((p,q)))))))
    return reps,idx,sorted(contacts),[(u,v,p,q) for (u,v),(p,q) in sorted(arcs)]


def vertex_orders(n,requirements):
    """A vertex a cannot be inserted between endpoints of an edge if its
    terminal face covers every port of that edge."""
    forbid=[[] for _ in range(n)]
    for x,y,z in requirements:
        forbid[z].append((1<<x,1<<y))
    def walk(mask,seq):
        if len(seq)==n:
            yield seq
            return
        for z in range(n):
            if mask&(1<<z):
                continue
            if any(bool(mask&x)!=bool(mask&y) for x,y in forbid[z]):
                continue
            yield from walk(mask|(1<<z),seq+[z])
    yield from walk(0,[])


class BudgetExceeded(Exception):
    pass


def search(tiles,budget=3_000_000,max_orders=10000):
    vertices,em=carrier_graph(tiles)
    a,edges=full_assembly(vertices,em)
    reps,idx,contacts,arcs=exact_contacts(a)
    blocks,chains=block_layout(a,vertices,edges)
    nv=len(vertices);n=len(blocks);full=(1<<n)-1
    bf={idx[f]:i for i,block in enumerate(blocks) for f in block}
    internal={idx[f]:j for block in blocks for j,f in enumerate(block)}
    # Contact constraints between different blocks are independent of
    # the internal order chosen in the six-face vertex blocks.
    distinct={(min(bf[u],bf[v]),max(bf[u],bf[v]),bf[s]) for u,v,s in contacts
              if len({bf[u],bf[v],bf[s]})==3}
    arc4=set()
    for u,v,p,q in arcs:
        x,y,z,w=bf[u],bf[v],bf[p],bf[q]
        if len({x,y,z,w})==4:
            arc4.add(tuple(sorted((tuple(sorted((x,y))),tuple(sorted((z,w)))))))
    arc_by=[[] for _ in range(n)]
    for (u,v),(p,q) in sorted(arc4):
        t=(u,v,p,q)
        for b in t:arc_by[b].append(t)
    vi={v:i for i,v in enumerate(sorted(vertices))}
    reach=[0]*nv;max_fold=[]
    for A,B,w in edges:
        reach[vi[A]]=max(reach[vi[A]],w[0])
        reach[vi[B]]=max(reach[vi[B]],128-w[-1])
        max_fold.append(max(fold_x(w[:i],p) for i,p in enumerate(w)))
    forbidden=[(ch[0],ch[-1],z) for ch,m in zip(chains,max_fold) for z in range(nv)
               if z not in (ch[0],ch[-1]) and reach[z]>m]
    checked=visited=completed=0

    def tick():
        nonlocal visited
        visited+=1
        if visited>budget:
            raise BudgetExceeded

    def solve_order(order):
        nonlocal completed
        vp={v:i for i,v in enumerate(order)}
        preds=[0]*n;direction={}
        def edge(x,y):preds[y]|=1<<x
        for x,y in zip(order,order[1:]):edge(x,y)
        for chain in chains:
            ch=chain if vp[chain[0]]<vp[chain[-1]] else chain[::-1]
            for x,y in zip(ch,ch[1:]):
                edge(x,y);direction[min(x,y),max(x,y)]=(x,y)
        options=[FAN_OPTIONS[:] for _ in range(nv)]
        # Within-vertex contacts constrain only that vertex's local order.
        for u,v,s in contacts:
            x,y,z=bf[u],bf[v],bf[s]
            if x==y:
                if x!=z:continue
                def permitted(o):
                    return not between(o[internal[u]],o[internal[s]],o[internal[v]])
            elif z in (x,y):
                first,last=direction[min(x,y),max(x,y)]
                f=u if z==x else v
                def permitted(o):
                    return o[internal[s]]<o[internal[f]] if z==first else o[internal[s]]>o[internal[f]]
            else:
                continue
            if z<nv:
                options[z]=[o for o in options[z] if permitted(o)]
                if not options[z]:return None
            elif not permitted((0,1)):
                return None
        forbidden_between=[[] for _ in range(n)]
        for x,y,z in distinct:
            l,r=direction[min(x,y),max(x,y)]
            forbidden_between[z].append((1<<l,1<<r))
        def allowed(mask,j):
            return (not mask&(1<<j) and not preds[j]&~mask and
                    not any(mask&l and not mask&r for l,r in forbidden_between[j]))

        @lru_cache(None)
        def can_finish(mask):
            # Necessary nonpenetration-only lookahead. It deliberately
            # ignores nonlocal coincident-arc constraints.
            tick()
            if mask==full:return True
            return any(allowed(mask,j) and can_finish(mask|(1<<j)) for j in range(n))

        if not can_finish(0):
            return None
        pos=[-1]*n
        def dfs(mask,seq):
            nonlocal completed
            tick()
            if mask==full:
                completed+=1
                for choice in product(*options):
                    tick()
                    rr=[8*pos[bf[i]]+(choice[bf[i]][internal[i]] if bf[i]<nv else internal[i])
                        for i in range(len(reps))]
                    if any(between(rr[u],rr[s],rr[v]) for u,v,s in contacts):
                        continue
                    if any(not noncross((rr[u],rr[v]),(rr[p],rr[q])) for u,v,p,q in arcs):
                        continue
                    w={"order":seq,"fan_ranks":[list(l) for l in choice]}
                    # Recompute actual ranks and validate the full exact
                    # geometry again independently of the search pruning.
                    ranks=witness_layer_order(a,vertices,edges,w)
                    validate_local_signs(a,ranks)
                    result=layer_check(a,ranks)
                    require(result["pass"],"search returned a false layer witness")
                    return w,result
                return None
            for j in range(n):
                if not allowed(mask,j):continue
                pos[j]=len(seq)
                bad=False
                for arc in arc_by[j]:
                    values=[pos[i] for i in arc]
                    if values.count(-1)<=1:
                        u,v,p,q=[n if k==-1 else k for k in values]
                        if not noncross((u,v),(p,q)):
                            bad=True;break
                nm=mask|(1<<j)
                if not bad and can_finish(nm):
                    result=dfs(nm,seq+[j])
                    if result is not None:return result
                pos[j]=-1
            return None
        return dfs(0,[])

    answer=None;status="no witness found in searched block model"
    try:
        for order in vertex_orders(nv,forbidden):
            checked+=1
            if checked>max_orders:
                raise BudgetExceeded
            answer=solve_order(order)
            if answer is not None:
                status="verified witness";break
    except BudgetExceeded:
        status="bounded search inconclusive"
    result={"status":status,"vertices":nv,"seams":len(edges),"blocks":n,
            "face_count":len(reps),"nonpenetration_contacts":len(contacts),
            "collinear_arc_relations":len(arcs),"steps":visited,"vertex_orders":checked,
            "complete_block_orders":completed,
            "tiles":[[x,y,TILES[p[0]],p[1]] for (x,y),p in sorted(tiles.items())]}
    if answer:
        result["witness"],result["exact_layer_replay"]=answer
    return result


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--tile",type=int,choices=range(9),default=0)
    parser.add_argument("--pair",action="store_true",
                        help="fixed legal Γ--Θ(1) adjacent pair on side 0")
    parser.add_argument("--budget",type=int,default=3_000_000)
    parser.add_argument("--max-orders",type=int,default=10000)
    parser.add_argument("--out",type=Path)
    args=parser.parse_args()
    if args.pair:
        p=(0,0);q=(2,1)
        require(match(label(p,0),label(q,3)),"pair must be source legal")
        tiles={(0,0):p,(1,0):q}
    else:
        tiles={(0,0):(args.tile,0)}
    result=search(tiles,args.budget,args.max_orders)
    if args.out:
        args.out.write_text(json.dumps(result,indent=2,ensure_ascii=False)+"\n")
    print(json.dumps(result,indent=2,ensure_ascii=False))


if __name__=="__main__":
    main()
