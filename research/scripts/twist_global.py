"""Global flat-foldability of a whole twist (open question D1‴).

Crease pattern (complex plane, ω = e^{2πi/n}, θ = π/n):
  inner polygon P = B_0 … B_{n−1}, B_k = r ωᵏ;
  pleat strip S_k between the parallel rays from B_k and B_{k+1} in direction u_k = ωᵏ δ;
  wedge W_k at B_k between the rays u_{k−1} and u_k;
  δ fixed by the pleat angle β = arg((ω − 1)/δ) (basic pattern: β = π/2 + θ, δ = 1).
Paper: the outer polygon A_k = ωᵏ ('outer'), or a disc of radius R ('disc').

Fold: P fixed face up; S_k reflected in B_kB_{k+1}; W_k reflected again in its ray. The
layer order of the folded faces is a SAT problem over the overlapping pairs (above/below):
  transitivity  — no 3-cycle among faces with a common overlap;
  taco–tortilla — a face whose interior meets a folded crease is not between its two faces;
  taco–taco     — two creases folded onto the same segment, on the same side, do not interleave.
These are the standard constraints of flat folding (all edges here are folded creases).

Prints, per (n, r, β): faces, overlapping pairs, satisfiable?, the local orders at the inner
vertices (letters of flat_classification, ′ = reversed) and the inner-edge assignment.
"""
import cmath
import math
from itertools import combinations, permutations

from pysat.solvers import Glucose4
import shapely
from shapely.geometry import LineString, Polygon

AREA, LEN, GRID = 1e-9, 1e-7, 1e-10


def meet(a, b):
    """Overlay on a fine precision grid: GEOS's floating overlay can return an empty
    intersection for polygons sharing a vertex (e.g. a folded wedge covering the polygon)."""
    return shapely.intersection(a, b, grid_size=GRID)
ORDERS = {(4, 1, 2, 3): 'A', (2, 1, 4, 3): 'B', (1, 2, 3, 4): 'C', (3, 2, 1, 4): 'D'}
ORDERS |= {tuple(5 - x for x in k): v + "′" for k, v in list(ORDERS.items())}


def refl(p, u):
    return lambda z: p + (u / u.conjugate()) * (z - p).conjugate()


def poly(pts):
    return Polygon([(z.real, z.imag) for z in pts])


def cpts(g):
    return [complex(x, y) for x, y in g.exterior.coords[:-1]]


def twist(n, r, beta_deg, paper='outer', R=1.0, L=50.0):
    w = cmath.exp(2j * math.pi / n)
    d = (w - 1) / abs(w - 1) * cmath.exp(-1j * math.radians(beta_deg))
    B = [r * w ** k for k in range(n)]
    u = [w ** k * d for k in range(n)]
    sheet = poly([w ** k for k in range(n)]) if paper == 'outer' else \
        poly([R * cmath.exp(2j * math.pi * j / 256) for j in range(256)])
    faces, maps, up = {'P': poly(B)}, {'P': lambda z: z}, {'P': True}
    creases = []
    for k in range(n):
        b0, b1 = B[k], B[(k + 1) % n]
        faces[f'S{k}'] = poly([b0, b1, b1 + L * u[k], b0 + L * u[k]]).intersection(sheet)
        faces[f'W{k}'] = poly([b0, b0 + L * u[k - 1], b0 + L * u[k]]).intersection(sheet)
        maps[f'S{k}'] = refl(b0, b1 - b0)
        up[f'S{k}'], up[f'W{k}'] = False, True
    for k in range(n):
        b0, b1 = B[k], B[(k + 1) % n]
        maps[f'W{k}'] = (lambda f, g: lambda z: f(g(z)))(maps[f'S{k}'], refl(b0, u[k]))
        ray = lambda p, v: LineString([(p.real, p.imag), ((p + L * v).real, (p + L * v).imag)])
        creases += [('P', f'S{k}', LineString([(b0.real, b0.imag), (b1.real, b1.imag)])),
                    (f'S{k}', f'W{k}', ray(b0, u[k]).intersection(sheet)),
                    (f'S{k}', f'W{(k + 1) % n}', ray(b1, u[k]).intersection(sheet))]
    # sanity: a planar subdivision of the sheet, and Kawasaki (both paths to W_k agree)
    assert abs(sum(f.area for f in faces.values()) - sheet.area) < 1e-6
    for k in range(n):
        alt = refl(B[k], u[k - 1])
        z = B[k] + 0.3 * u[k - 1] + 0.1 * u[k]
        assert abs(maps[f'W{k}'](z) - maps[f'S{(k - 1) % n}'](alt(z))) < 1e-9
    return faces, maps, up, creases, B


def solve(n, r, beta, **kw):
    faces, maps, up, creases, B = twist(n, r, beta, **kw)
    img = {f: poly([maps[f](z) for z in cpts(g)]) for f, g in faces.items()}
    names = sorted(img)
    idx = {f: i for i, f in enumerate(names)}
    over = {(a, b) for a, b in combinations(names, 2) if meet(img[a], img[b]).area > AREA}
    var = {p: i + 1 for i, p in enumerate(sorted(over))}

    def above(a, b):  # literal "a above b"
        return var[(a, b)] if (a, b) in var else -var[(b, a)]

    ov = lambda a, b: (a, b) in over or (b, a) in over
    cls = []
    for a, b, c in combinations(names, 3):
        if ov(a, b) and ov(b, c) and ov(a, c) and \
                meet(meet(img[a], img[b]), img[c]).area > AREA:
            cls += [[-above(a, b), -above(b, c), -above(c, a)],
                    [-above(b, a), -above(c, b), -above(a, c)]]
    fold = []
    for f, g, seg in creases:
        s = LineString([(maps[f](z).real, maps[f](z).imag)
                        for z in (complex(*seg.coords[0]), complex(*seg.coords[-1]))])
        p0, p1 = sorted((complex(*s.coords[0]), complex(*s.coords[-1])),
                        key=lambda z: (round(z.real, 9), round(z.imag, 9)))  # canonical direction
        side = lambda h: math.copysign(1, ((complex(*img[h].centroid.coords[0]) - p0)
                                           * (p1 - p0).conjugate()).imag)
        assert side(f) == side(g)
        fold.append((f, g, s, side(f)))
        for h in names:
            if h not in (f, g) and ov(f, h) and ov(g, h) and \
                    meet(s, img[h].buffer(-1e-9)).length > LEN:
                cls += [[-above(f, h), -above(h, g)], [-above(g, h), -above(h, f)]]
    for (f1, g1, s1, d1), (f2, g2, s2, d2) in combinations(fold, 2):
        four = (f1, g1, f2, g2)
        if d1 != d2 or len(set(four)) < 4 or meet(s1.buffer(1e-9), s2).length < LEN or \
                not all(ov(a, b) for a, b in combinations(four, 2)):
            continue
        for perm in permutations(four):
            pos = {x: i for i, x in enumerate(perm)}
            lo, hi = sorted((pos[f1], pos[g1]))
            if (lo < pos[f2] < hi) != (lo < pos[g2] < hi):
                cls.append([-above(a, b) for a, b in combinations(four, 2)
                            if pos[a] > pos[b]] + [-above(b, a) for a, b in
                                                    combinations(four, 2) if pos[b] > pos[a]])
    with Glucose4(bootstrap_with=cls) as sat:
        if not sat.solve():
            return dict(faces=len(names), pairs=len(over), sat=False)
        model = set(sat.get_model())
    is_above = lambda a, b: above(a, b) in model

    def local(k):  # ranks of (S_k, P, S_{k−1}, W_k), reversed to the model's orientation
        four = [f'S{k}', 'P', f'S{(k - 1) % n}', f'W{k}']
        rank = [1 + sum(is_above(x, y) for y in four if y != x and ov(x, y)) for x in four]
        return ORDERS.get(tuple(5 - x for x in rank), str(rank))

    mv = lambda f, g: 'M' if (is_above(f, g) if up[f] else is_above(g, f)) else 'V'
    return dict(faces=len(names), pairs=len(over), sat=True,
                vertices=''.join(local(k) for k in range(n)),
                inner=''.join(mv('P', f'S{k}') for k in range(n)))


if __name__ == '__main__':
    print('basic pattern (β = 90° + 180°/n), paper = outer polygon')
    for n in (3, 4, 5, 6, 8):
        for r in (0.2, 0.33, 0.5, 0.7):
            print(f'  n={n} r={r}:', solve(n, r, 90 + 180 / n))
    print('perpendicular pleats (β = 90°) and other angles, paper = disc of radius R')
    for n, beta in ((3, 90), (3, 50), (3, 130), (4, 90), (6, 90), (6, 45), (6, 150)):
        for r, R in ((0.3, 1.0), (0.3, 2.0)):
            print(f'  n={n} β={beta} r={r} R={R}:', solve(n, r, beta, paper='disc', R=R))
