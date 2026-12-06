#!/usr/bin/env python3
"""Independent replay of the offline paper-motif prototype; Python stdlib + Node.

Ordinals and angles are checked using fractions and the single-vertex interval
model. Coordinates/overlap screens are numerical diagnostics, not Lean proofs
or physical or global folded-state certificates.
"""
from __future__ import annotations

import argparse
import csv
from decimal import Decimal, localcontext
from fractions import Fraction as F
import hashlib
from itertools import combinations, permutations
import io
import json
import math
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]
LAB = ROOT / "lab/mechanical-metamaterials.html"
REFERENCE = ROOT / "research/mechanical-metamaterials/reference-sweep.csv"
PIN = "2f47524761690734dd79b6ef772ffda0ec871128"
EXPECTED_BLOBS = {
    "FujimotoOrigami/Twist.lean": "0589249b54d894f3e5a5bda58bee57572aa86459",
    "FujimotoOrigami/TwistFolding.lean": "355dc0c4c81083f383a0aa12b36a97d85631408b",
    "FujimotoOrigami/TwistGluing.lean": "e92ccfae621b69472ac89b75e38df903d1a1615d",
    "research/scripts/twist_layer_orders.py": "06b187ec04893503f05bbfa2d211d911741158d0",
    "research/directions/mechanical-metamaterials.md": "76aa29c156d3593e95a9bd87304f41d6f6f30c39",
    "research/finite-regime.md": "dc635152fe206f014102ccc74394b9271f2ede82",
}
COUNTS = (7, 9, 12, 30)
AREA_TOL = 1e-9
COORD_TOL = 1e-8
PERMS = list(permutations(range(1, 5)))
PI_DEC = Decimal("3.141592653589793238462643383279502884197169399375105820974944592307816406286")
RANK_NAMES = {
    (4, 1, 2, 3): "A", (2, 1, 4, 3): "B",
    (1, 2, 3, 4): "C", (3, 2, 1, 4): "D",
}
RANK_NAMES.update({tuple(5-x for x in l): name+"′" for l, name in list(RANK_NAMES.items())})


def git_blob(data: bytes) -> str:
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def matches_source(path: str, data: bytes) -> bool:
    return git_blob(data) == EXPECTED_BLOBS[path]


def verify_source(source: dict):
    assert source["commit"] == PIN and source["blobs"] == EXPECTED_BLOBS
    # Require the pinned semantic contract, even if other prose tracks change.
    for path in (*[p for p in EXPECTED_BLOBS if p.endswith(".lean")],
                 "research/scripts/twist_layer_orders.py"):
        actual = (ROOT / path).read_bytes()
        assert matches_source(path, actual), f"{path}: source changed; review and rebind the local witness contract"
        assert not matches_source(path, actual + b"\n-- substitution control")
    for name in ("twist_gluable_of_le", "flat_classification", "creaseMV_T", "pleat_width_gen",
                 "twist_directions_scale", "twist_vertex_flat_gen"):
        assert name in source["theorems"], name


def f(q):
    return F(*q)


def expected_beta(n, mode):
    return {"radial": F(1, 2)+F(1, n), "normal": F(1, 2),
            "low": F(2, n), "high": 1-F(2, n)}[mode]


def local_oracle(n: int, beta: F):
    """Enumerate all 24 local stacks using rational folded angular intervals.

    The crease pairs correspond to b,c,d,a of TwistFolding.lean. Do not use
    the classified inequalities from the browser to compute admissible orders.
    """
    if n < 3 or not 0 < beta < 1:
        return set()
    two_th = F(2, n)
    q = beta-1+two_th
    intervals = [(0, beta), (q, beta), (q, two_th), (0, two_th)]
    creases = [(0,1,beta), (1,2,q), (2,3,two_th), (3,0,F(0))]
    legal = set()
    for ranks in PERMS:
        def between(i, j, k):
            return min(ranks[i], ranks[j]) < ranks[k] < max(ranks[i], ranks[j])
        pierces = any(lo < p < hi and between(i, j, k)
                      for i, j, p in creases for k, (lo, hi) in enumerate(intervals)
                      if k not in (i,j))
        crosses = any(p == q0 and between(i,j,k) != between(i,j,l)
                      for (i,j,p),(k,l,q0) in combinations(creases,2)
                      if not {i,j}&{k,l})
        if not (pierces or crosses):
            legal.add(ranks)
    return legal


def mv(ranks):
    a,b,c,d = ranks
    return "".join("M" if k else "V" for k in (b<a, b<c, d<c, d<a))


def cycle_exists(n, legal):
    """Two-state reachability with a fixed initial edge, not n-fold enumeration."""
    transitions = {(mv(l)[1], mv(l)[0]) for l in legal}
    for first in ("M", "V"):
        reached = {first}
        for _ in range(n):
            reached = {v for u,v in transitions if u in reached}
        if first in reached:
            return True
    return False


def verify_local(n, beta, actual, *, auto=True):
    legal = local_oracle(n, beta)
    assert {tuple(o["ranks"]) for o in actual["available"]} == legal
    for o in actual["available"]:
        assert o["name"] == RANK_NAMES[tuple(o["ranks"])]
        assert o["mv"] == mv(o["ranks"])
        assert abs(o["mv"].count("M")-o["mv"].count("V")) == 2
    if not legal:
        assert actual["exists"] is None and not actual["check"]["ok"]
        return
    e = cycle_exists(n, legal)
    assert actual["exists"] is e
    cert = actual["cycle"]
    vertex_count = sum(tuple(o["ranks"]) in legal for o in cert)
    edge_count = sum(mv(o["ranks"])[0] == mv(cert[(k+1)%n]["ranks"])[1]
                     for k,o in enumerate(cert)) if len(cert) == n else 0
    ok = vertex_count == n and edge_count == n
    assert actual["check"] == {"ok":ok,"vertices":vertex_count,"edges":edge_count}
    assert not ok or e
    if auto:
        assert ok == e
    assert actual["localConcurrentLayers"] == 4
    lo = max(F(0), beta-1+F(2,n))
    hi = min(beta,F(2,n))
    assert f(actual["localCommonAnglePi"]) == hi-lo > 0


def sin_decimal(x):
    """Taylor recurrence at high precision, independent of JS/libm."""
    with localcontext() as ctx:
        ctx.prec = 72
        x = +x
        total = term = x
        k = 1
        while abs(term) > Decimal(1).scaleb(-68):
            term *= -x*x/Decimal(2*k*(2*k+1))
            total += term
            k += 1
        return +total


def width_oracle(n,beta):
    with localcontext() as ctx:
        ctx.prec = 70
        return float(2*sin_decimal(PI_DEC/Decimal(n))*
                     sin_decimal(PI_DEC*Decimal(beta.numerator)/Decimal(beta.denominator)))


def z(point):
    return complex(*point)


def close(a,b,tol=COORD_TOL):
    assert abs(a-b) <= tol, (a,b,abs(a-b))


def cross(a,b):
    return (a.conjugate()*b).imag


def signed_area(ps):
    return sum(cross(a,b) for a,b in zip(ps,ps[1:]+ps[:1]))/2


def reflect(p,a,b):
    # Independent complex formula for reflection in an affine line.
    v = b-a
    assert abs(v)>1e-14
    return a+v/v.conjugate()*(p-a).conjugate()


def intersection_area(p,q):
    """Convex polygon intersection by candidate points + monotone convex hull.

    This differs from the browser's sequential half-plane clipping.
    """
    if signed_area(p)<0:
        p=p[::-1]
    if signed_area(q)<0:
        q=q[::-1]
    pe=list(zip(p,p[1:]+p[:1]))
    qe=list(zip(q,q[1:]+q[:1]))
    def inside(x,edges):
        return all(cross(b-a,x-a)>=-1e-11 for a,b in edges)
    candidates=[x for x in p if inside(x,qe)]+[x for x in q if inside(x,pe)]
    for a,b in pe:
        for c,d in qe:
            den=cross(b-a,d-c)
            if abs(den)<1e-13:
                continue
            s=cross(c-a,d-c)/den
            t=cross(c-a,b-a)/den
            if -1e-10<=s<=1+1e-10 and -1e-10<=t<=1+1e-10:
                candidates.append(a+s*(b-a))
    # Merge numerically coincident candidates before lexicographic sorting.
    # Hull orientation uses exact integers on a much finer grid than AREA_TOL.
    scale=10**12
    pts=sorted({(round(v.real*scale),round(v.imag*scale)) for v in candidates})
    if len(pts)<3:
        return 0.
    def orient(a,b,c):
        return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    def half(points):
        h=[]
        for x in points:
            while len(h)>=2 and orient(h[-2],h[-1],x)<=0:
                h.pop()
            h.append(x)
        return h
    hull=half(pts)[:-1]+half(pts[::-1])[:-1]
    return abs(sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(hull,hull[1:]+hull[:1])))/(2*scale**2) if len(hull)>=3 else 0.


def audit_geometry(c, independent_overlaps=True):
    n,R,r,beta=c["n"],c["R"],f(c["r"]),f(c["betaPi"])
    assert c["printOK"] and c["geometry"]["ok"], c["id"]
    g=c["geometry"]
    A,B=[list(map(z,g[name])) for name in ("A","B")]
    C,E=[[z(x["p"]) for x in g[name]] for name in ("C","E")]
    unit=lambda angle: complex(math.cos(angle),math.sin(angle))
    dirs=[unit(2*math.pi*k/n+math.pi*float(F(1,2)+F(1,n)-beta)) for k in range(n)]
    theta=math.pi/n
    normals=[unit(2*math.pi*(k+.5)/n) for k in range(n)]
    def boundary(p):
        test=[(h.conjugate()*p).real-math.cos(theta) for h in normals]
        assert max(test)<COORD_TOL and abs(max(test))<COORD_TOL
    wf=width_oracle(n,beta)
    close(c["widthFactor"],wf,2e-14)
    close(c["widthMm"],R*float(r)*wf,2e-12)
    close(c["sideMm"],2*R*math.sin(theta),2e-12)
    for k in range(n):
        j=(k+1)%n
        close(A[k],unit(2*math.pi*k/n))
        close(B[k],float(r)*A[k])
        boundary(C[k]);boundary(E[k])
        for start,end in ((B[k],C[k]),(B[j],E[k])):
            v=(end-start)/dirs[k]
            assert v.real>0
            close(v.imag,0)
        close(abs(cross(dirs[k],B[j]-B[k])),float(r)*wf)
        if beta==expected_beta(n,"radial"):
            close(C[k],A[k])
            close(E[k],A[k]+float(r)*(A[j]-A[k]))
    faces={face["id"]:(face,list(map(z,face["points"]))) for face in g["faces"]}
    assert len(faces)==2*n+1 and len(g["lines"])==3*n
    close(sum(signed_area(p) for _,p in faces.values()),signed_area(A))
    for face,p in faces.values():
        assert signed_area(p)>0 and all(cross(p[(j+1)%len(p)]-p[j],p[(j+2)%len(p)]-p[(j+1)%len(p)])>=-COORD_TOL for j in range(len(p)))
        for v in p:
            assert all((normal.conjugate()*v).real<=math.cos(theta)+COORD_TOL for normal in normals)
    if independent_overlaps:
        for (_,p),(_,q0) in combinations(faces.values(),2):
            assert intersection_area(p,q0)<AREA_TOL, c["id"]+" unfolded partition overlap"
    # Replay transforms through the literal inner edge and each parallel crease.
    proj=g["projection"]
    assert proj["ok"]
    projected={face["id"]:list(map(z,face["points"])) for face in proj["faces"]}
    for name,(face,p) in faces.items():
        actual=projected[name]
        if face["kind"]=="C":
            expected=p
        elif face["kind"]=="P":
            k=face["k"];j=(k+1)%n
            expected=[reflect(v,B[k],B[j]) for v in p]
        else:
            k=face["k"];j=(k-1)%n
            expected=[reflect(reflect(v,B[k],E[j]),B[j],B[k]) for v in p]
            alt=[reflect(reflect(v,B[k],C[k]),B[k],B[(k+1)%n]) for v in p]
            for v,w in zip(expected,alt):
                close(v,w)
        for v,w in zip(expected,actual):
            close(v,w)
        close(abs(signed_area(actual)),signed_area(p))
    allp=[v for p in projected.values() for v in p]
    for observed,expected in zip(proj["bbox"],[min(v.real for v in allp),min(v.imag for v in allp),max(v.real for v in allp),max(v.imag for v in allp)]):
        close(observed,expected)
    if independent_overlaps:
        pairs=set()
        for a,b in combinations(faces,2):
            if set(faces[a][0]["incident"])&set(faces[b][0]["incident"]):
                continue
            if intersection_area(projected[a],projected[b])>AREA_TOL:
                pairs.add(frozenset((a,b)))
        observed={frozenset((a,b)) for a,b,_ in proj["pairs"]}
        assert pairs==observed, (c["id"],len(pairs),len(observed),pairs^observed)
        assert len(pairs)==proj["nonincidentPairsAboveTolerance"]
    assert all(proj[key]=="unresolved" for key in ("globalLayerStatus","motionStatus","thicknessStatus"))
    return g["diagnostics"],proj


def run_js():
    # Execute the actual embedded core, not a shadow implementation.
    harness = r"""
const fs=require("node:fs"), vm=require("node:vm"), html=fs.readFileSync(process.argv[1],"utf8");
const scripts=[...html.matchAll(/<script\b[^>]*>([\s\S]*?)<\/script>/g)];
for(const s of scripts)new vm.Script(s[1]);
const core=html.match(/<script id="motif-core">([\s\S]*?)<\/script>/);
if(!core)throw Error("missing core");
const ctx={module:{exports:{}}};vm.createContext(ctx);vm.runInContext(core[1],ctx);
const m=ctx.module.exports, cases=m.sweep(75), angular=[], restricted=[], extra=[];
for(const n of [3,4,7,9,12,30]){
  const seen=new Map();
  function add(b){seen.set(b.join("/"),b)}
  for(let i=0;i<=1800;i+=7)add(m.q(i,1800));
  for(const mode of ["radial","normal","low","high"]){const b=m.betaFor(n,mode);add(b);for(const sign of [-1,1])add(m.q(1000*b[0]+sign,1000*b[1]));}
  add(m.q(1));add(m.q(0));
  for(const b of seen.values())angular.push({n,b,actual:m.gluing(n,b)});
  for(const b of [m.q(1,10),m.q(1,2),m.q(9,10),m.betaFor(n,"low"),m.betaFor(n,"high")])
    for(const policy of ["A","B","C","D"])for(const rev of [false,true])restricted.push({n,b,policy,rev,actual:m.gluing(n,b,policy,rev)});
}
for(const n of m.counts){
  for(const percent of [1,20,78,99])for(const tenths of [1,199,777,1411,1799])
    extra.push(m.makeCase(n,85,m.q(percent,100),m.q(tenths,1800)));
}
console.log(JSON.stringify({source:m.source,controls:m.controls(),cases,angular,restricted,extra,csv:m.csv(cases.map(m.row))}));
"""
    proc = subprocess.run(["node","-e",harness,str(LAB)], check=True, capture_output=True, text=True)
    return json.loads(proc.stdout)


def verify_reference(csv_output, write):
    if write:
        REFERENCE.write_bytes(csv_output.encode())
    given=list(csv.DictReader(io.StringIO(csv_output)))
    expected=list(csv.DictReader(REFERENCE.open(newline="")))
    assert len(given)==len(expected)==96
    for a,b in zip(given,expected):
        assert a.keys()==b.keys()
        for key in a:
            if key in ("alpha_deg","width_over_rR","width_mm","candidate_bbox_x_mm","candidate_bbox_y_mm"):
                close(float(a[key]),float(b[key]),1e-9)
            else:
                assert a[key]==b[key], (a["id"],key,a[key],b[key])


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--write-reference",action="store_true",help="Regenerate the checked reference CSV")
    args=parser.parse_args()
    data=run_js()
    verify_source(data["source"])
    print("PASS pinned Lean/script blob identities and source substitution controls")
    assert all(c["ok"] for c in data["controls"])
    for c in data["angular"]:
        verify_local(c["n"],f(c["b"]),c["actual"])
    for c in data["restricted"]:
        verify_local(c["n"],f(c["b"]),c["actual"],auto=False)
    print(f"PASS {len(data['angular'])} rational-angle classifications and {len(data['restricted'])} restricted/reversed witnesses; {len(data['controls'])} boundary/negative controls")
    cases=data["cases"]
    assert len(cases)==96 and len({c["id"] for c in cases})==96
    assert {c["n"] for c in cases}==set(COUNTS)
    assert {f(c["r"]) for c in cases}=={F(1,4),F(1,3),F(1,2)}
    assert {(c["direction"],c["hand"]) for c in cases}=={(a,b) for a in ("radial","normal","low","high") for b in ("cw","ccw")}
    max_partition=max_seam=max_width=0.0
    for c in cases:
        assert f(c["betaPi"])==expected_beta(c["n"],c["direction"])
        assert c["geometry"]["radial"]==(c["direction"]=="radial")
        verify_local(c["n"],f(c["betaPi"]),c["gluing"])
        diag,proj=audit_geometry(c,independent_overlaps=c["hand"]=="ccw")
        max_partition=max(max_partition,diag["partitionAreaError"])
        max_width=max(max_width,diag["widthError"])
        max_seam=max(max_seam,proj["seamResidual"])
    print(f"PASS 96 sweep cases; independent convex-hull intersection replay for 48 unique canonical layouts")
    print(f"Normalized residual maxima: partition {max_partition:.3g}, width {max_width:.3g}, reflected seam {max_seam:.3g}")
    for n in COUNTS:
        c=next(x for x in cases if x["n"]==n and f(x["r"])==F(1,3) and x["direction"]=="radial")
        print(f"n={n:2d} radial w/(rR)={c['widthFactor']:.12f}, w={c['widthMm']:.6f} mm; nonincident projected pairs={c['geometry']['projection']['nonincidentPairsAboveTolerance']}")
    accepted=0
    for c in data["extra"]:
        n,beta=c["n"],f(c["betaPi"])
        verify_local(n,beta,c["gluing"])
        # Near degeneracy may legitimately fail the conservative float screen.
        # A refusal must never yield a printable candidate.
        assert c["geometry"]["ok"] or not c["printOK"]
        if c["printOK"]:
            audit_geometry(c,independent_overlaps=False)
            accepted+=1
    print(f"PASS {len(data['extra'])} extreme/custom inputs ({accepted} screened layouts accepted, {len(data['extra'])-accepted} refused)")
    verify_reference(data["csv"],args.write_reference)
    print("PASS deterministic 96-row reference CSV (float fields within 1e-9)")
    print("SCOPE: local theorem instantiation and numerical layout/projection only; unresolved global order, motion and thickness.")


if __name__=="__main__":
    main()
