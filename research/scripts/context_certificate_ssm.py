#!/usr/bin/env python3
"""Next-token certificates for faithful rounding of a diagonal selective-SSM state.

Model class (a time-varying diagonal case of context_certificate.py):
  state     h_t = R_t(Abar_t * h_{t-1} + drive_t),  h_0 = 0, coordinates p = (c, n)
  readout   v[c] = (sum_n h_T[c,n] C[n] + Du[c]) * gate[c];  r = resid + Wout v;
            decision = argmax_k L_k . (g * r)
  rounding  faithful onto 2^-f Z at every step (floor or ceil per coordinate)

For the last layer of a Mamba language model this is exact: no later layer reads the
state, the final RMSNorm only divides g * r by a positive scalar, and gate, Du, resid
and Wout are fixed by the prompt. Everything else is computed once, unrounded, by the
declared extraction (mamba_reference.py) and enters here as literal float64 data, which
are exact dyadic rationals.

The margin to rival k is affine in the injected errors e_t with gains
q_k[c] gate[c] C[n] prod_{s>t} Abar_s[c,n], where q_k = Wout^T (g * (L_j - L_k)).
Hence width_k = sum_c |q_k[c]| kappa_c with a rival-independent
kappa_c = |gate[c]| sum_n |C[n]| sum_t eps_t prod_{s>t} Abar_s[c,n], computed exactly.

Rivals are decided in two tiers. A float64 screen with explicit rounding-error bounds
(gamma_n = n u / (1 - n u), applied to every inner product, any summation order)
clears rivals whose margin lower bound exceeds their width upper bound. Every rival
the screen does not clear is recomputed in exact rational arithmetic, and gets a
replayed floor/ceil witness if its exact lower bound is not positive.
"""
from __future__ import annotations

import argparse
import json
from fractions import Fraction as Q
from hashlib import sha256
from math import floor
from operator import mul
from pathlib import Path

import numpy as np

SCHEMA = "context-certificate-ssm/v1"
BASE = "f55215556db2f0ce2e360447fae0924a7a35d931"
FIELDS = ("Abar", "drive", "C", "Du", "gate", "Wout", "resid", "g", "L")
U = 2.0 ** -53


# ---------- exact dyadic helpers ----------

def ints(a: np.ndarray):
    """Exact (integer array as Python ints, shift) with a = ints * 2^-shift."""
    flat = [Q(float(x)) for x in np.asarray(a, dtype=np.float64).ravel()]
    shift = max((x.denominator.bit_length() - 1 for x in flat), default=0)
    return [x.numerator << (shift - (x.denominator.bit_length() - 1)) for x in flat], shift


def frac_vec(values, shift):
    return [Q(v, 1 << shift) for v in values]


def common(v):
    """Fractions with power-of-two denominators to (ints, shift)."""
    shift = max(x.denominator.bit_length() - 1 for x in v)
    return [x.numerator << (shift - (x.denominator.bit_length() - 1)) for x in v], shift


class ExactMatrix:
    """A float64 matrix held as exact Python ints, for exact rows-times-vector products."""

    def __init__(self, M: np.ndarray):
        self.shape = M.shape
        flat, self.shift = ints(M)
        n = M.shape[1]
        self.rows = [flat[i * n:(i + 1) * n] for i in range(M.shape[0])]

    def apply(self, v):
        vi, vs = common(v)
        return [Q(sum(map(mul, row, vi)), 1 << (self.shift + vs)) for row in self.rows]

    def apply_t(self, v):
        vi, vs = common(v)
        n = self.shape[1]
        acc = [0] * n
        for x, row in zip(vi, self.rows):
            if x:
                acc = [a + x * r for a, r in zip(acc, row)]
        return [Q(a, 1 << (self.shift + vs)) for a in acc]


# ---------- instance ----------

class Instance:
    def __init__(self, arrays: dict, meta: dict):
        missing = set(FIELDS) - set(arrays)
        if missing:
            raise ValueError(f"missing arrays {sorted(missing)}")
        self.a = {k: np.asarray(arrays[k], dtype=np.float64) for k in FIELDS}
        self.meta = meta
        T, di, ds = self.a["Abar"].shape
        V, dm = self.a["L"].shape
        ok = [self.a["drive"].shape == (T, di, ds), self.a["C"].shape == (ds,),
              self.a["Du"].shape == (di,), self.a["gate"].shape == (di,),
              self.a["Wout"].shape == (dm, di), self.a["resid"].shape == (dm,),
              self.a["g"].shape == (dm,), V >= 2, len(meta["frac_bits"]) == T,
              all(np.isfinite(v).all() for v in self.a.values()),
              (self.a["Abar"] >= 0).all(),
              all((self.a[k].astype(np.float32) == self.a[k]).all() for k in ("L", "g", "Wout"))]
        if not all(ok):
            raise ValueError("inconsistent or non-finite instance")
        self.T, self.di, self.ds, self.V, self.dm = T, di, ds, V, dm
        self.eps = [Q(1, 2 ** int(f)) for f in meta["frac_bits"]]

    @property
    def sha256(self) -> str:
        h = sha256()
        for k in FIELDS:
            h.update(k.encode())
            h.update(np.ascontiguousarray(self.a[k]).tobytes())
        return h.hexdigest()

    def flat(self, k, t=None):
        x = self.a[k] if t is None else self.a[k][t]
        return [Q(float(v)) for v in x.ravel()]


def lattice(x: Q, eps: Q, how: str) -> Q:
    y = x / eps
    f = floor(y)
    if how == "floor" or y == f:
        return f * eps
    if how == "ceil":
        return (f + 1) * eps
    if how == "nearest-even":
        d = y - f
        return (f + 1 if d > Q(1, 2) or (d == Q(1, 2) and f % 2) else f) * eps
    raise ValueError(how)


def trajectory(inst: Instance, choose):
    """choose(t, p, gain-free) -> rounding mode; None means unrounded."""
    h = [Q(0)] * (inst.di * inst.ds)
    for t in range(inst.T):
        A, b = inst.flat("Abar", t), inst.flat("drive", t)
        pre = [a * x + y for a, x, y in zip(A, h, b)]
        h = [x if (m := choose(t, p)) is None else lattice(x, inst.eps[t], m) for p, x in enumerate(pre)]
    return h


def readout_vector(inst: Instance, h, Wout: ExactMatrix):
    """g * r as exact fractions."""
    C, Du, gate = inst.flat("C"), inst.flat("Du"), inst.flat("gate")
    ds = inst.ds
    v = [(sum((h[c * ds + n] * C[n] for n in range(ds)), Q(0)) + Du[c]) * gate[c] for c in range(inst.di)]
    r = [x + y for x, y in zip(inst.flat("resid"), Wout.apply(v))]
    return [gi * ri for gi, ri in zip(inst.flat("g"), r)]


def kappa(inst: Instance):
    """kappa_c exactly: |gate| sum_n |C_n| sum_t eps_t prod_{s>t} Abar_s, by a forward sweep."""
    acc = [Q(0)] * (inst.di * inst.ds)
    for t in range(inst.T):
        A = inst.flat("Abar", t)
        acc = [a * x + inst.eps[t] for a, x in zip(A, acc)]  # acc_t = Abar_t acc_{t-1} + eps_t
    # acc now holds sum_t eps_t prod_{s>t} Abar_s (the last step's eps enters unpropagated)
    C, gate = inst.flat("C"), inst.flat("gate")
    return [abs(gate[c]) * sum((abs(C[n]) * acc[c * inst.ds + n] for n in range(inst.ds)), Q(0))
            for c in range(inst.di)]


# ---------- sound float64 screen ----------

def gamma(n: int) -> float:
    return n * U / (1 - n * U)


def up(x, n):
    """Inflate a nonnegative float computed with at most n roundings so it bounds the real value."""
    return np.nextafter(x * (1 + gamma(n + 4)), np.inf) + 2 ** -1000


def screen(inst: Instance, y_exact, kap, j):
    """Boolean mask of rivals provably cleared, and their float slack.

    Error accounting (u = 2^-53, gamma_n = n u / (1 - n u), any summation order):
      y      = fl(y_exact)                     |y - y_exact| <= u |y|/(1-u)
      z      = fl(L y)                          |z - L y_exact| <= gamma_(dm+2) |L||y|
      Lg     = L * g, exact (float32 inputs)
      Q      = fl(Lg Wout)                      |Q - Lg Wout| <= gamma_dm |Lg||Wout|
    Every bound is itself computed in float and then inflated by up().
    """
    L, g, Wout, dm, di = inst.a["L"], inst.a["g"], inst.a["Wout"], inst.dm, inst.di
    y = np.array([float(x) for x in y_exact])
    z = L @ y
    zb = up(up(np.abs(L) @ np.abs(y), dm) * gamma(dm + 2), 1)
    Lg = L * g
    Qm = Lg @ Wout
    Qb = up(up(np.abs(Lg) @ np.abs(Wout), dm) * gamma(dm), 1)
    kf = np.nextafter(np.array([float(x) for x in kap]), np.inf)
    diff = np.abs(Qm[j][None, :] - Qm) * (1 + 2 * U) + Qb[j][None, :] + Qb
    width_hi = up(diff @ kf, di + 8)
    dz = z[j] - z
    lower = dz - up(zb[j] + zb + np.abs(dz) * 4 * U, 4)
    margin = lower - width_hi
    cleared = margin > 4 * U * (np.abs(lower) + width_hi) + 2.0 ** -1000
    cleared[j] = False
    return cleared, margin


# ---------- certificate ----------

def evaluate(inst: Instance, max_exact: int = 200) -> dict:
    Wout = ExactMatrix(inst.a["Wout"])
    h_ref = trajectory(inst, lambda t, p: "nearest-even")
    y_ref = readout_vector(inst, h_ref, Wout)
    z_ref = inst.a["L"] @ np.array([float(x) for x in y_ref])
    j = int(np.argmax(z_ref))
    h_nom = trajectory(inst, lambda t, p: None)
    y_nom = readout_vector(inst, h_nom, Wout)
    kap = kappa(inst)
    cleared, slack = screen(inst, y_nom, kap, j)
    exact_rows, refuting, open_ = [], None, []
    g = inst.flat("g")
    C, gate = inst.flat("C"), inst.flat("gate")

    pending = [int(k) for k in np.argsort(slack, kind="stable") if k != j and not cleared[k]]
    for k in pending:
        lk = [Q(float(a)) - Q(float(b)) for a, b in zip(inst.a["L"][j], inst.a["L"][k])]
        m_hat = sum((a * b for a, b in zip(lk, y_nom)), Q(0))
        q = Wout.apply_t([gi * li for gi, li in zip(g, lk)])
        width = sum((abs(a) * b for a, b in zip(q, kap)), Q(0))
        row = dict(k=k, nominal_margin=str(m_hat), width=str(width), lower=str(m_hat - width))
        if m_hat - width <= 0:
            sign = [q[c] * gate[c] * C[n] for c in range(inst.di) for n in range(inst.ds)]
            wit = [["floor" if s > 0 else "ceil" for s in sign] for _ in range(inst.T)]
            h = trajectory(inst, lambda t, p: wit[t][p])
            yk = readout_vector(inst, h, Wout)
            realized = sum((a * b for a, b in zip(lk, yk)), Q(0))
            row.update(realized=str(realized), witness_rule="floor where gain > 0, else ceil")
            if realized <= 0:
                refuting = k
            else:
                open_.append(k)
        exact_rows.append(row)
        if refuting is not None or len(exact_rows) >= max_exact:
            break  # a replayed witness decides; past the cap the verdict can only be unresolved
    unexamined = len(pending) - len(exact_rows)
    decision = "refuse" if refuting is not None else ("unresolved" if open_ or unexamined else "accept")
    finite = slack[cleared]
    return dict(schema=SCHEMA, source_base=BASE, instance_sha256=inst.sha256, meta=inst.meta,
                semantics="faithful-fixed-point/diagonal-ssm/v1", target=j, decision=decision,
                refuting_competitor=refuting, open_competitors=open_,
                screen_cleared=int(cleared.sum()), exact_rivals=exact_rows,
                unexamined=unexamined,
                min_screen_slack=float(finite.min()) if finite.size else None,
                reference_top5=[int(i) for i in np.argsort(-z_ref)[:5]])


def load(npz: Path, meta_path: Path) -> Instance:
    with np.load(npz) as d:
        arrays = {k: d[k] for k in d.files}
    return Instance(arrays, json.loads(meta_path.read_text()))


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("npz", type=Path)
    p.add_argument("meta", type=Path)
    p.add_argument("--bits", type=int, nargs="+", required=True)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--max-exact", type=int, default=200)
    a = p.parse_args()
    with np.load(a.npz) as d:
        arrays = {k: d[k] for k in d.files}
    base = json.loads(a.meta.read_text())
    reports = []
    for f in a.bits:
        meta = dict(base, frac_bits=[f] * arrays["Abar"].shape[0])
        r = evaluate(Instance(arrays, meta), a.max_exact)
        reports.append(r)
        print(f"f={f}: target {r['target']} decision {r['decision']} screen-cleared {r['screen_cleared']} "
              f"exact {len(r['exact_rivals'])} unexamined {r['unexamined']} open {r['open_competitors'][:5]}",
              flush=True)
    a.output.write_text(json.dumps(reports, indent=1) + "\n")


if __name__ == "__main__":
    main()
