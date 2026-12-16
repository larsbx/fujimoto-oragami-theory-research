#!/usr/bin/env python3
"""Independent checker for context-certificate-ssm/v1 reports.

Usage: check_context_certificate_ssm.py REPORT.json INSTANCE.npz INSTANCE.json [--index I]

Shares no code with context_certificate_ssm.py. It re-derives kappa by a backward
sweep, the nominal and witness trajectories by its own exact replay, and its own float
screen with a different evaluation order (logits as (L*g) r rather than L (g*r)). An
accept is confirmed only if every rival is cleared by this checker's screen or by this
checker's exact arithmetic; the producer's screen is never trusted.
"""
import argparse
import json
from fractions import Fraction
from hashlib import sha256
from math import floor
from pathlib import Path

import numpy as np

FIELDS = ("Abar", "drive", "C", "Du", "gate", "Wout", "resid", "g", "L")
BASE = "f55215556db2f0ce2e360447fae0924a7a35d931"
EPS64 = 2.0 ** -53


class Rejected(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Rejected(msg)


def fr(x):
    return Fraction(float(x))


def to_lattice(x, step, mode):
    y = x / step
    lo = floor(y)
    if y == lo or mode == "floor":
        return lo * step
    if mode == "ceil":
        return (lo + 1) * step
    half = Fraction(1, 2)
    return (lo + (y - lo > half or (y - lo == half and lo % 2 == 1))) * step


def bound(n):
    return n * EPS64 / (1 - n * EPS64)


def safe(x, n):
    return np.nextafter(x * (1 + bound(n + 6)), np.inf) + 2.0 ** -1000


def check(report, arrays, meta):
    a = {k: np.asarray(arrays[k], dtype=np.float64) for k in FIELDS}
    h = sha256()
    for k in FIELDS:
        h.update(k.encode())
        h.update(np.ascontiguousarray(a[k]).tobytes())
    need(report["schema"] == "context-certificate-ssm/v1", "wrong schema")
    need(report["source_base"] == BASE, "stale or foreign source base")
    need(report["instance_sha256"] == h.hexdigest(), "instance hash mismatch")
    need(report["meta"] == meta, "metadata differs from the instance")
    need(all((a[k].astype(np.float32) == a[k]).all() for k in ("L", "g", "Wout")), "weights are not float32")
    need((a["Abar"] >= 0).all(), "negative transition")
    T, di, ds = a["Abar"].shape
    V = a["L"].shape[0]
    steps = [Fraction(1, 2 ** int(f)) for f in meta["frac_bits"]]
    need(len(steps) == T, "precision schedule length")

    Ab = [[fr(x) for x in a["Abar"][t].ravel()] for t in range(T)]
    dr = [[fr(x) for x in a["drive"][t].ravel()] for t in range(T)]
    C, Du, gate = ([fr(x) for x in a[k]] for k in ("C", "Du", "gate"))
    resid, g = [fr(x) for x in a["resid"]], [fr(x) for x in a["g"]]
    Wout = [[fr(x) for x in row] for row in a["Wout"]]

    def replay(mode_of):
        st = [Fraction(0)] * (di * ds)
        for t in range(T):
            st = [x * y + z for x, y, z in zip(Ab[t], st, dr[t])]
            st = [v if mode_of(t, p) is None else to_lattice(v, steps[t], mode_of(t, p)) for p, v in enumerate(st)]
        return st

    def resid_out(st):
        v = [gate[c] * (Du[c] + sum((st[c * ds + n] * C[n] for n in range(ds)), Fraction(0))) for c in range(di)]
        return [rv + sum((w * x for w, x in zip(row, v)), Fraction(0)) for rv, row in zip(resid, Wout)]

    def margin(r, k, j):
        return sum(((fr(a["L"][j][i]) - fr(a["L"][k][i])) * g[i] * r[i] for i in range(len(r))), Fraction(0))

    # kappa by a backward sweep
    kap = []
    for c in range(di):
        tot = Fraction(0)
        for n in range(ds):
            acc, prod = Fraction(0), Fraction(1)
            for t in reversed(range(T)):
                acc += steps[t] * prod
                prod *= Ab[t][c * ds + n]
            tot += abs(C[n]) * acc
        kap.append(abs(gate[c]) * tot)

    j = report["target"]
    need(0 <= j < V, "target out of range")
    r_nom = resid_out(replay(lambda t, p: None))

    # own float screen: z = (L*g) r
    Lg = a["L"] * a["g"]
    rf = np.array([float(x) for x in r_nom])
    z = Lg @ rf
    zb = safe(safe(np.abs(Lg) @ np.abs(rf), Lg.shape[1]) * bound(Lg.shape[1] + 3), 1)
    Qm = (a["Wout"].T @ Lg.T).T
    Qb = safe(safe((np.abs(a["Wout"]).T @ np.abs(Lg).T).T, Lg.shape[1]) * bound(Lg.shape[1]), 1)
    kf = np.nextafter(np.array([float(x) for x in kap]), np.inf)
    width_hi = safe((np.abs(Qm[j] - Qm) * (1 + 2 * EPS64) + Qb[j] + Qb) @ kf, di + 8)
    dz = z[j] - z
    lower = dz - safe(zb[j] + zb + np.abs(dz) * 4 * EPS64, 4)
    ok = lower - width_hi > 4 * EPS64 * (np.abs(lower) + width_hi) + 2.0 ** -1000
    ok[j] = True

    rows = {r["k"]: r for r in report["exact_rivals"]}
    need(len(rows) == len(report["exact_rivals"]), "duplicate exact rivals")

    def exact(k):
        lk = [(fr(a["L"][j][i]) - fr(a["L"][k][i])) * g[i] for i in range(len(g))]
        m = sum((x * y for x, y in zip(lk, r_nom)), Fraction(0))
        q = [sum((lk[i] * Wout[i][c] for i in range(len(lk))), Fraction(0)) for c in range(di)]
        return m, sum((abs(x) * y for x, y in zip(q, kap)), Fraction(0)), q

    for k, r in rows.items():
        m, w, q = exact(k)
        need(r["nominal_margin"] == str(m) and r["width"] == str(w) and r["lower"] == str(m - w),
             f"exact numbers for rival {k} differ")
        if m - w <= 0:
            sign = [q[c] * gate[c] * C[n] for c in range(di) for n in range(ds)]
            realized = margin(resid_out(replay(lambda t, p: "floor" if sign[p] > 0 else "ceil")), k, j)
            need(r.get("realized") == str(realized), f"witness replay for rival {k} differs")
        else:
            need("realized" not in r, f"closed rival {k} carries a witness")

    decision = report["decision"]
    if decision == "accept":
        for k in np.flatnonzero(~ok):
            k = int(k)
            if k in rows:
                need(Fraction(rows[k]["lower"]) > 0, f"rival {k} not cleared")
            else:
                m, w, _ = exact(k)
                need(m - w > 0, f"rival {k} is not cleared by this checker")
        need(not report["open_competitors"] and report["unexamined"] == 0, "accept with open rivals")
    elif decision == "refuse":
        k = report["refuting_competitor"]
        need(k in rows and Fraction(rows[k]["realized"]) <= 0, "refutation does not replay")
    elif decision == "unresolved":
        need(report["refuting_competitor"] is None, "unresolved verdict names a refutation")
        need(all(Fraction(r.get("realized", "1")) > 0 for r in rows.values()), "an examined witness refutes")
        opened = sorted(k for k, r in rows.items() if "realized" in r)
        need(sorted(report["open_competitors"]) == opened, "open rivals misreported")
        need(opened or report["unexamined"] > 0, "unresolved with nothing open")
    else:
        raise Rejected(f"unknown decision {decision!r}")
    return decision


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("report", type=Path)
    p.add_argument("npz", type=Path)
    p.add_argument("meta", type=Path)
    p.add_argument("--index", type=int, nargs="*")
    a = p.parse_args()
    reports = json.loads(a.report.read_text())
    reports = reports if isinstance(reports, list) else [reports]
    with np.load(a.npz) as d:
        arrays = {k: d[k] for k in d.files}
    base = json.loads(a.meta.read_text())
    for i in a.index if a.index is not None else range(len(reports)):
        r = reports[i]
        meta = dict(base, frac_bits=r["meta"]["frac_bits"])
        try:
            print(f"PASS: f={r['meta']['frac_bits'][0]} {check(r, arrays, meta)}", flush=True)
        except Rejected as e:
            raise SystemExit(f"REJECT [{i}]: {e}")


if __name__ == "__main__":
    main()
