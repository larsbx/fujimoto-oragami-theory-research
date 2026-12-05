"""Enumerate every valid layer order at a twist vertex (TwistFolding.lean model).

Sectors (folded intervals, degrees; theta = 180/n, beta = pleat angle):
  1: [0, beta] up      2: [Q, beta] down      3: [Q, 2 theta] up      4: [0, 2 theta] down
with Q = beta - 180 + 2 theta. Creases b, c, d, a join 1|2, 2|3, 3|4, 4|1.

An order (bottom to top) is valid when no crease pierces a layer covering its folded
position and coincident creases do not cross. Prints, for each theta, the breakpoints in
beta where the set of valid orders changes, with each order's M/V string (b, c, d, a).
Expected: order 2341 iff beta >= 2 theta, 2143 iff beta <= 180 - 2 theta,
1234 iff beta >= 180 - 2 theta, 3214 iff beta <= 2 theta (flat_classification).
Then checks which n-cycles of vertices glue along the shared inner edges (twist_gluable_iff).
"""
from itertools import combinations, permutations, product

UP = {1: True, 2: False, 3: True, 4: False}


def creases(beta, th):
    q = beta - 180 + 2 * th
    return {1: (0, beta), 2: (q, beta), 3: (q, 2 * th), 4: (0, 2 * th)}, \
        [(1, 2, beta), (2, 3, q), (3, 4, 2 * th), (4, 1, 0)]


def valid(beta, th, order):
    sheets, cs = creases(beta, th)
    lay = {s: order.index(s) for s in sheets}
    between = lambda p, s, q: min(lay[p], lay[q]) < lay[s] < max(lay[p], lay[q])
    pierce = any(lo < x < hi and between(p, s, q)
                 for p, q, x in cs for s, (lo, hi) in sheets.items() if s not in (p, q))
    cross = any(abs(x - y) < 1e-9 and between(p, r, q) != between(p, s, q)
                for (p, q, x), (r, s, y) in combinations(cs, 2) if not {p, q} & {r, s})
    return not (pierce or cross)


def mv(order):
    lay = {s: order.index(s) for s in UP}
    m = lambda p, q: lay[q] < lay[p] if UP[p] else lay[p] < lay[q]
    return ''.join('M' if m(p, q) else 'V' for p, q in [(1, 2), (2, 3), (3, 4), (4, 1)])


def gluable(n, th, beta):
    """Local states at an n-cycle of inner vertices that agree on each shared inner edge:
    crease c at vertex k+1 = crease b at vertex k (TwistGluing.lean)."""
    def bc(o):
        lay = {s: o.index(s) for s in UP}
        return lay[2] < lay[1], lay[2] < lay[3]
    orders = [o for o in permutations((1, 2, 3, 4)) if valid(beta, th, o)]
    return any(all(bc(w[(k + 1) % n])[1] == bc(w[k])[0] for k in range(n))
               for w in product(orders, repeat=n))


if __name__ == '__main__':
    for n in (3, 4, 6, 8):
        th = 180 / n
        print(f'n = {n} (theta = {th:g})')
        prev = None
        for beta in (x / 2 for x in range(1, 360)):
            ok = tuple(o for o in permutations((1, 2, 3, 4)) if valid(beta, th, o))
            if ok != prev:
                print(f'  beta >= {beta:6g}:', ' '.join(f"{''.join(map(str, o))}:{mv(o)}" for o in ok))
                prev = ok
    print('n-cycles that do not glue (integer beta): expected only n = 3, beta in (60, 120)')
    for n in (3, 4, 5, 6):
        bad = [b for b in range(1, 180) if not gluable(n, 180 / n, b)]
        print(f'  n = {n}:', f'beta in [{bad[0]}, {bad[-1]}], {len(bad)} values' if bad else 'none')
