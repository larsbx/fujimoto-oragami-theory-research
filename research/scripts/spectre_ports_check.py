#!/usr/bin/env python3
"""Independent exact replay of the Spectre–Fujimoto boundary interface.

The independent input is the signed edge word in Smith et al. (2024),
Fig. 4.2, starting at the top vertex and going counterclockwise. '-' means
the reference arrow follows boundary traversal. '+' means against it.
Compare to the absolute direction exponents in the Lean transcription of
Baake et al., Fig. 3. No geometry is certified flat-foldable by this script.
"""
from __future__ import annotations

import argparse
from collections import Counter, deque
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import re


TILES = "Γ Δ Θ Λ Ξ Π Σ Φ Ψ".split()
# a,b,c,d,e,z,t,h = α, β, γ, δ, ε, ζ, θ, η.
KINDS = "abcdezth"
ROWS = [
    "b- a- a+ c- d- b+",
    "z- c+ b+ e- a+ c-",
    "b- c+ b+ t+ b+ h",
    "b- c+ b+ e- a+ t-",
    "b- a- e+ t+ b+ h",
    "b- a- e+ e- a+ t-",
    "d+ z+ b+ e- a+ c-",
    "b- c+ b+ e- e+ h",
    "b- a- e+ e- e+ h",
]
WORDS = [tuple(row.split()) for row in ROWS]
POSES = list(product(range(9), range(6)))
DIRS = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
ROOTS = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
# Source/target in Baake et al. Eq. (1) for reference direction 'up'.
# Delta's corrected tail is s^5: forced by Fig. 3; the printed s^4 is
# intentionally retained in a negative control below.
ENDS = [
    ((2, 3), (0, 0)), ((1, 1), (2, 4)), ((2, 5), (2, 0)),
    ((2, 5), (2, 2)), ((1, 1), (0, 0)), ((2, 5), (2, 4)),
    ((2, 5), (1, 0)), ((1, 1), (1, 0)),
]
PRINTED_ENDS = ENDS[:3] + [((2, 4), (2, 2))] + ENDS[4:]


def require(condition, description):
    if not condition:
        raise AssertionError(description)


def label(p, k):
    t, r = p
    return WORDS[t][(k - r) % 6]


def num(l):
    if l == "h":
        return 8
    i = KINDS.index(l[0])
    return i + 1 if l[1] == "-" else 15 - i


def balanced(l):
    if l == "h":
        return (32,)
    a = KINDS.index(l[0]) + 1
    return ((32-2*a, 32-a, 32, 32+3*a) if l[-1] == "-"
            else (32-3*a, 32, 32+a, 32+2*a))


def reverse64(w):
    return tuple(64-n for n in w[::-1])


def balanced_word(p):
    return tuple(balanced(label(p, k)) for k in range(6))


def port_word(p):
    return tuple(num(label(p, k)) for k in range(6))


def absolute(l, k):
    i = KINDS.index(l[0])
    # Fig. 3 absolute referencing: traversal e0 points down-left, r^2.
    return i, (k + 2 + (3 if l.endswith("+") else 0)) % 6


def key(m):
    i, r = m
    return (i, r % 3 if i == 7 else r)


def match(a, b):
    return a[0] == b[0] and (a == b == "h" or a[1] != b[1])


def vertex_rotate(v, r):
    i, phase = v
    return (i, (phase + r) % (6 if i == 2 else 2))


def boundary_ends(l, k, ends=ENDS):
    i, r = absolute(l, k)
    pair = tuple(vertex_rotate(v, r) for v in ends[i])
    return pair if r == (k + 2) % 6 else pair[::-1]


def matrix_rank(rows):
    a = [[F(x) for x in row] for row in rows]
    pivot = 0
    for col in range(len(a[0])):
        index = next((i for i in range(pivot, len(a)) if a[i][col]), None)
        if index is None:
            continue
        a[pivot], a[index] = a[index], a[pivot]
        scale = a[pivot][col]
        a[pivot] = [v / scale for v in a[pivot]]
        for i, row in enumerate(a):
            if i != pivot and row[col]:
                a[i] = [v - row[col] * u for v, u in zip(row, a[pivot])]
        pivot += 1
    return pivot


def expected_lean_tables():
    root = Path(__file__).resolve().parents[2]
    s = (root / "FujimotoOrigami/SpectreHexagon.lean").read_text()
    src = s.split("def standardEdge", 1)[1].split("/-- Direction in which", 1)[0]
    rows = [
        [tuple(map(int, x)) for x in re.findall(r"\((\d),(\d)\)", line)]
        for line in src.splitlines() if "--" in line
    ]
    require(rows == [[absolute(l, k) for k, l in enumerate(word)] for word in WORDS],
            "independent Fig. 4.2 signs disagree with Lean Fig. 3 transcription")
    src = s.split("def referenceEnds", 1)[1].split("def directedEnds", 1)[0]
    pairs = [
        tuple(tuple(map(int, v)) for v in re.findall(r"vertex (\d) (\d)", line))
        for line in src.splitlines() if "--" in line
    ]
    require(pairs == ENDS, "Lean endpoint table differs from independently checked incidence data")


def face_residual(p, ends):
    counts = Counter()
    for k in range(6):
        a, b = boundary_ends(label(p, k), k, ends)
        counts[a] -= 1
        counts[b] += 1
    return {f"{'pqs'[v[0]]}{v[1]}": n for v, n in sorted(counts.items()) if n}


class UnionFind:
    def __init__(self, elements):
        self.parent = {e: e for e in elements}

    def find(self, x):
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def merge(self, a, b):
        self.parent[self.find(a)] = self.find(b)


def table_checks():
    expected_lean_tables()
    words = {port_word(p): p for p in POSES}
    require(len(words) == 54, "port words must decode uniquely")
    require(all(len(set(w)) > 1 for w in words), "uniform port word accepted")
    require(all(0 < n < 16 for w in words for n in w), "non-interior port")
    require(not any(tuple(16 - n for n in w[::-1]) in words for w in words),
            "reflected port signature accepted")
    bw = {balanced_word(p): p for p in POSES}
    require(len(bw) == 54, "balanced signature must decode uniquely")
    require(not any(tuple(reverse64(w) for w in b[::-1]) in bw for b in bw),
            "balanced reflected word accepted")
    for b in bw:
        for w in b:
            require(32 in w and all(0 < n < 64 for n in w) and
                    tuple(sorted(set(w))) == w and sum(w) == 32*len(w),
                    "balanced midpoint/mean/interior")
    edges = {key(absolute(label(p, k), k)) for p in POSES for k in range(6)}
    corners = {(p, k): boundary_ends(label(p, k), k)[0] for p in POSES for k in range(6)}
    require(len(edges) == 45 and len(set(corners.values())) == 10, "AP inventory")
    for p, k in corners:
        require(boundary_ends(label(p, k), k)[1] == corners[p, (k + 1) % 6],
                "corner closure")
    # Independent construction of the vertex equivalence relation:
    # do not use endpoint labels when performing the unions.
    uf = UnionFind(corners)
    checks = accepted = 0
    for p, q, k in product(POSES, POSES, range(6)):
        j = (k + 3) % 6
        l, m = label(p, k), label(q, j)
        good = match(l, m)
        literal = F(num(l), 16) == 1 - F(num(m), 16)
        require(good == literal == (balanced(l) == reverse64(balanced(m))) ==
                (key(absolute(l, k)) == key(absolute(m, j))),
                "edge matching disagrees with the affine marks")
        checks += 1
        if good:
            accepted += 1
            uf.merge((p, k), (q, (j + 1) % 6))
            uf.merge((p, (k + 1) % 6), (q, j))
    classes = {}
    for v, name in corners.items():
        classes.setdefault(uf.find(v), set()).add(name)
    require(len(classes) == 10 and all(len(c) == 1 for c in classes.values()),
            "corner quotient differs from corrected endpoint representation")
    require(len({next(iter(c)) for c in classes.values()}) == 10, "vertex labels not bijective")
    require(all(not face_residual(p, ENDS) for p in POSES), "corrected boundary not closed")
    bad = {TILES[t]: res for t in range(9) if (res := face_residual((t, 0), PRINTED_ENDS))}
    require(bad == {"Γ": {"s4": -1, "s5": 1}, "Σ": {"s3": 1, "s4": -1}},
            "printed delta discrepancy changed")
    return {
        "oriented_poses": len(words),
        "edge_classes": len(edges),
        "corner_classes_from_independent_quotient": len(classes),
        "aligned_pose_pair_checks": checks,
        "accepted_pose_pairs": accepted,
        "rejected_pose_pairs": checks - accepted,
        "reflected_words_rejected": len(words),
        "balanced_words": len(bw),
        "balanced_reflected_words_rejected": len(bw),
        "printed_delta_boundary_of_boundary_residuals": bad,
    }


def closure_checks():
    mat = []
    residuals = {}
    for t, word in enumerate(WORDS):
        rows = [[0] * 7 for _ in range(2)]
        for k, l in enumerate(word):
            if l == "h":
                continue
            i = KINDS.index(l[0])
            sign = 1 if l[-1] == "-" else -1
            for j in (0, 1):
                rows[j][i] += sign * ROOTS[k][j]
        mat.extend(rows)
        # Actual proposed signed offsets are (j+1)/16 - 1/2 = (j-7)/16.
        residuals[TILES[t]] = [str(sum(F(i - 7, 16) * v for i, v in enumerate(row)))
                               for row in rows]
    chosen = [16, 17, 5, 4, 1, 14, 2]  # Ψ x/y, Θ y/x, Γ y, Φ x, Δ x
    require(matrix_rank(mat) == matrix_rank([mat[i] for i in chosen]) == 7, "closure rank")
    require(all(r != ["0", "0"] for r in residuals.values()), "one-port cell unexpectedly closes")
    return {"closure_equations": 18, "directional_offsets": 7, "rank": 7,
            "rank_seven_witness_rows": chosen, "specific_port_closure_residuals": residuals}


# Independent exact algebra in Q(w), w^2 = w - 1.
def zmul(a, b):
    x, y = a
    u, v = b
    return (x * u - y * v, x * v + y * u + y * v)


def zconj(a):
    x, y = a
    return (x + y, -y)


def zdiv(a, b):
    n = zmul(b, zconj(b))
    require(n[1] == 0 and n[0] != 0, "noninvertible divisor")
    return tuple(v / n[0] for v in zmul(a, zconj(b)))


def refl(u, z):
    return zmul(zdiv(u, zconj(u)), zconj(z))


def geometric_controls():
    one, w = (F(1), F(0)), (F(0), F(1))
    edge = (F(-1), F(1))
    z = one
    for u in (one, edge, one, edge):
        z = refl(u, z)
    require(z == zmul(w, w) and z != one, "hex seam crossing must fail")
    ratios = [F(i, 16) for i in range(1, 16)]
    pair_count = triangle_count = 0
    for r, s in product(ratios, repeat=2):
        # Both coordinates of the boundary mark on A=1, B=w.
        require(((1-r, r) == (s, 1-s)) == (r+s == 1), "reversed boundary mark")
        pair_count += 1
    for r, s, t in product(ratios, repeat=3):
        if r+s == r+t == s+t == 1:
            require(r == s == t == F(1, 2), "triangular complement control")
            triangle_count += 1
    require(triangle_count == 1, "triangle solution count")
    require(not any(abs(m-(3-m)) == 2 for m in range(4)), "Maekawa degree three")
    return {"rational_pair_checks": pair_count, "complement_triples_tested": len(ratios)**3,
            "complement_triple_solutions": triangle_count,
            "seam_reflection_1_in_1_w_basis": [str(v) for v in z]}


def bits(mask):
    while mask:
        lb = mask & -mask
        yield lb.bit_length() - 1
        mask ^= lb


def solve_patch(radius, central_tile):
    coords = [(x, y) for x in range(-radius, radius + 1)
              for y in range(-radius, radius + 1)
              if max(abs(x), abs(y), abs(x + y)) <= radius]
    at = {site: i for i, site in enumerate(coords)}
    adj = [[(k, at[n]) for k, (a, b) in enumerate(DIRS)
            if (n := (x + a, y + b)) in at] for x, y in coords]
    allowed = [[sum(1 << j for j, q in enumerate(POSES)
                    if match(label(p, k), label(q, (k + 3) % 6)))
                for p in POSES] for k in range(6)]
    full = (1 << len(POSES)) - 1
    nodes = 0

    def propagate(dom, start):
        queue = deque(start)
        while queue:
            i = queue.popleft()
            for k, j in adj[i]:
                support = 0
                for p in bits(dom[i]):
                    support |= allowed[k][p]
                new = dom[j] & support
                if not new:
                    return False
                if new != dom[j]:
                    dom[j] = new
                    queue.append(j)
        return True

    def dfs(dom):
        nonlocal nodes
        nodes += 1
        i = min((i for i, d in enumerate(dom) if d.bit_count() > 1),
                key=lambda i: (dom[i].bit_count(), i), default=None)
        if i is None:
            return dom
        for p in bits(dom[i]):
            trial = dom.copy()
            trial[i] = 1 << p
            if propagate(trial, [i]) and (result := dfs(trial)) is not None:
                return result
        return None

    domains = [full] * len(coords)
    domains[at[(0, 0)]] = 1 << (6 * central_tile)
    solution = dfs(domains) if propagate(domains, [at[(0, 0)]]) else None
    require(solution is not None, f"no finite witness for {TILES[central_tile]}")
    poses = [POSES[next(bits(d))] for d in solution]
    # Independently replay every interface, not just the solver's supports.
    links = 0
    for i, nb in enumerate(adj):
        for k, j in nb:
            if i < j:
                p, q = poses[i], poses[j]
                a, b = label(p, k), label(q, (k+3) % 6)
                require(match(a, b), "solver edge mismatch")
                require(F(num(a), 16) + F(num(b), 16) == 1, "solver port mismatch")
                require(balanced(a) == reverse64(balanced(b)), "solver balanced-port mismatch")
                require(boundary_ends(a, k) == boundary_ends(b, (k+3) % 6)[::-1],
                        "solver vertex mismatch")
                links += 1
    require(poses[at[(0, 0)]] == (central_tile, 0), "fixed seed changed")
    return {"radius": radius, "center": TILES[central_tile], "cells": len(coords),
            "internal_interfaces": links, "search_nodes": nodes,
            "witness": [[x, y, TILES[p[0]], p[1]] for (x, y), p in zip(coords, poses)]}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--radius", type=int, default=3, choices=range(1, 6))
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    result = {"scope": "finite abstract port witnesses; not flat-foldability or global extension",
              "table": table_checks(), "closure": closure_checks(),
              "geometry": geometric_controls(),
              "patches": [solve_patch(args.radius, t) for t in range(9)]}
    if args.out:
        args.out.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n")
    overview = {**result, "patches": [{k: v for k, v in p.items() if k != "witness"}
                                     for p in result["patches"]]}
    print(json.dumps(overview, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
