#!/usr/bin/env python3
"""Sound all-layer accept for Mamba under faithful state rounding, by zonotope propagation.

Semantics (as in mamba_allayer_replay.py): the real-valued model in which every layer's SSM state
is replaced at every prompt step by some value within eps = 2^-f of it. Any faithful rounding onto
2^-f Z is such a value, so an enclosure for all |e| < eps covers every faithful rounding.

Every value is a zonotope  c + G·ε + diag(r)·η,  ε ∈ [-1,1]^m shared across tensors, η ∈ [-1,1]^S
private to one element. Linear maps act exactly on (c, G) and push r through |W|. Nonlinear
elementwise maps are linearised at the centre; the Taylor remainder ½·sup|φ''|·ρ² goes to r.
The selective scan is linearised as a whole (`ssm`): its first-order part is exact and keeps the
shared generators, the second-order remainder is bounded by an interval recurrence, and the
rounding errors of channel c are boxed per (t, c). Before out_proj the private radii are lifted to
shared generators, so first-order rounding noise keeps its correlation through the residual stream.

No order reduction: the residual keeps every generator (7,680 per layer, float32 storage with the
rounding loss moved to the private radius). Reduction is what makes zonotopes blow up here: boxing
the dropped generators (axis, Girard or PCA) grew the first-order radius ×3–10 per layer, against
roughly additive growth without it. Generators propagate through a layer by the nominal Jacobian
alone, so each layer runs twice: column chunks in "record" mode (generators only, Σ|G| per node
accumulated), then once in "replay" mode (private radii and remainders, reading the recorded Σ|G|).

Floating point: centres, generators and coefficients are float64. Each operation adds to r a bound
TAU·(|terms|) with TAU = 2^-36, which dominates the γ_n error of every sum here (n ≤ 2^16) and
assumes NumPy's exp/log1p/sqrt are accurate to 2^13 ulp. Soundness rests on that accounting; it is
tested, not formalised.

The final RMSNorm is a positive scale, so the target j beats rival k iff (L_j − L_k)·(g ⊙ x_T) > 0,
which is linear in the zonotope: accept iff every rival's lower bound is positive.
"""
import argparse
import json
from dataclasses import dataclass
from pathlib import Path

import numpy as np

TAU = 2.0 ** -36


def up(x):
    return x * (1 + TAU)


def sigmoid(x):
    """σ without cancellation: 1/(1 + e^−x) for x ≥ 0, e^x/(1 + e^x) otherwise."""
    e = np.exp(-np.abs(x))
    return np.where(x >= 0, 1 / (1 + e), e / (1 + e))


def widen(lo, hi, absolute=2.0 ** -1000):
    """Outward widening of a computed interval, covering the float error of its endpoints."""
    slack = TAU * (np.abs(lo) + np.abs(hi)) + absolute
    return lo - slack, hi + slack


def _bell(lo, hi):
    """σ(x)(1 − σ(x)) on [lo, hi]: even and decreasing in |x|. Returns (at the far end, at the point nearest 0)
    and those two |x| values."""
    near = np.abs(np.clip(0.0, lo, hi))
    far = np.maximum(np.abs(lo), np.abs(hi))
    bell = lambda x: sigmoid(x) * sigmoid(-x)
    return bell(far), bell(near), near, far


def curv_softplus(lo, hi):
    """softplus'' = σ(1 − σ) ∈ (0, ¼]."""
    b_far, b_near, _, _ = _bell(lo, hi)
    return widen(b_far, b_near, 1e-14)


def curv_silu(lo, hi):
    """silu'' = σ(1 − σ)·(2 − x·tanh(x/2)); x·tanh(x/2) is even and increasing in |x|."""
    b_far, b_near, near, far = _bell(lo, hi)
    h_lo, h_hi = 2 - far * np.tanh(far / 2), 2 - near * np.tanh(near / 2)
    prods = np.stack([b_far * h_lo, b_far * h_hi, b_near * h_lo, b_near * h_hi])
    return widen(prods.min(0), prods.max(0), 1e-14)  # absolute: 2 − x·tanh(x/2) cancels near its root


@dataclass(frozen=True)
class Z:
    c: np.ndarray  # centre, shape S
    G: np.ndarray  # shared generators, shape S + (m,)
    r: np.ndarray  # private radius >= 0, shape S
    extra: np.ndarray | float = 0.0  # Σ|G| of shared generators held elsewhere (two-pass mode)

    @property
    def m(self):
        return self.G.shape[-1]

    @property
    def gen(self):
        return up(np.abs(self.G).sum(-1) + self.extra)

    @property
    def rad(self):
        """Radius per element; a NaN from inf·0 in an overflowed bound reads as unbounded."""
        return np.nan_to_num(up(self.gen + self.r), nan=np.inf)

    def __getitem__(self, idx):
        idx = idx if isinstance(idx, tuple) else (idx,)
        extra = self.extra[idx] if isinstance(self.extra, np.ndarray) else self.extra
        return Z(self.c[idx], self.G[idx + (slice(None),)], self.r[idx], extra)

    @staticmethod
    def const(a):
        a = np.asarray(a, dtype=np.float64)
        return Z(a, np.zeros(a.shape + (0,)), np.zeros(a.shape))


def pad(G, m):
    return G if G.shape[-1] == m else np.concatenate([G, np.zeros(G.shape[:-1] + (m - G.shape[-1],))], -1)


class ZOps:
    """Zonotope backend. Activations (T, d), generators (T, d, m).

    mode None: one pass. mode "record": generators only (a column chunk; private radii are
    meaningless and private radii are not lifted); Σ|G| of every node output is accumulated.
    mode "replay": no shared generators except those lifted here; every node output gets the
    recorded Σ|G| as `extra`, so radii and remainders see all columns."""

    def __init__(self, eps, mode=None, table=None):
        self.eps, self.mode, self.table, self.k, self.acc = eps, mode, table, 0, []

    def _out(self, z):
        if self.mode == "record":
            a = np.abs(z.G).sum(-1)
            if self.k < len(self.acc):
                self.acc[self.k] = self.acc[self.k] + a
            else:
                self.acc.append(a)
        elif self.mode == "replay":
            z = Z(z.c, z.G, z.r, self.table[self.k])
        self.k += 1
        return z

    def linear(self, z, W, b=None):
        c = z.c @ W.T + (0 if b is None else b)
        fp = TAU * (np.abs(z.c) + z.rad)
        return self._out(Z(c, np.matmul(W, z.G), up((z.r + fp) @ np.abs(W).T + (0 if b is None else TAU * np.abs(b)))))

    def linear_lift(self, z, W, b=None):
        """linear() with z's private radii first lifted to fresh shared generators, one per element."""
        if self.mode == "record":
            return self.linear(z, W, b)
        T, d = z.c.shape
        new = np.zeros((T, W.shape[0], T, d))
        for t in range(T):
            new[t, :, t, :] = W * z.r[t]
        c = z.c @ W.T + (0 if b is None else b)
        fp = TAU * ((np.abs(z.c) + z.gen + z.r) @ np.abs(W).T + (0 if b is None else np.abs(b)))
        return self._out(Z(c, np.concatenate([np.matmul(W, z.G), new.reshape(T, W.shape[0], T * d)], -1), up(fp)))

    def lift(self, z):
        """Lift the private radii to fresh shared generators, one per element (exact)."""
        if self.mode == "record":
            return self._out(z)
        n = z.r.size
        new = np.zeros((n, n))
        new[np.arange(n), np.arange(n)] = z.r.reshape(-1)
        return self._out(Z(z.c, np.concatenate([z.G, new.reshape(z.r.shape + (n,))], -1), np.zeros_like(z.r), z.extra))

    def localbox(self, z, m0):
        """Box the generators created inside this layer (columns m0 onward) into the private radius."""
        if self.mode == "record":
            return self._out(z)
        return self._out(Z(z.c, z.G[..., :m0], up(z.r + np.abs(z.G[..., m0:]).sum(-1)), z.extra))

    def conv(self, z, k, b):
        T, K = z.c.shape[0], k.shape[1]
        c, G, r, fp = np.tile(b, (T, 1)).astype(np.float64), np.zeros_like(z.G), np.zeros_like(z.r), np.zeros_like(z.r)
        rad = z.rad
        for t in range(T):
            for s in range(K):
                tt = t - K + 1 + s
                if tt >= 0:
                    c[t] += k[:, s] * z.c[tt]
                    G[t] += k[:, s, None] * z.G[tt]
                    r[t] += np.abs(k[:, s]) * z.r[tt]
                    fp[t] += np.abs(k[:, s]) * (np.abs(z.c[tt]) + rad[tt])
        return self._out(Z(c, G, up(r + TAU * (fp + np.abs(b)))))

    def add(self, a, b):
        m = max(a.m, b.m)
        return self._out(Z(a.c + b.c, pad(a.G, m) + pad(b.G, m),
                           up(a.r + b.r + TAU * (np.abs(a.c) + np.abs(b.c) + a.rad + b.rad))))

    def mul(self, a, b):
        """Elementwise product with broadcasting of the value shape."""
        m = max(a.m, b.m)
        ra, rb = a.rad, b.rad
        c = a.c * b.c
        G = a.c[..., None] * pad(b.G, m) + b.c[..., None] * pad(a.G, m)
        r = np.abs(a.c) * b.r + np.abs(b.c) * a.r + ra * rb
        return self._out(Z(c, G, up(r + TAU * (np.abs(c) + np.abs(a.c) * rb + np.abs(b.c) * ra))))

    def scale(self, z, w):
        w = np.asarray(w, dtype=np.float64)
        return self._out(Z(z.c * w, z.G * w[..., None], up(z.r * np.abs(w) + TAU * np.abs(w) * (np.abs(z.c) + z.rad))))

    def elementwise(self, z, f, df, curv):
        """φ(z), linearised at the centre, with φ'' enclosed by curv(lo, hi) = (κ⁻, κ⁺) on
        [lo, hi] = [c − ρ, c + ρ]: the remainder ½φ''(ξ)δ² has modulus ≤ ½ρ²·max(|κ⁻|, |κ⁺|).
        (The centre stays at φ(c): the generator pass must linearise at the same points as the
        radius pass, and only the latter knows ρ.)"""
        rho = z.rad
        fc, d = f(z.c), df(z.c)
        k_lo, k_hi = curv(z.c - rho, z.c + rho)
        r = np.abs(d) * z.r + 0.5 * rho * rho * np.maximum(np.abs(k_lo), np.abs(k_hi))
        return self._out(Z(fc, d[..., None] * z.G, up(r + TAU * (np.abs(fc) + np.abs(d) * rho))))

    def silu(self, z):
        return self.elementwise(z, lambda x: x * sigmoid(x), lambda x: sigmoid(x) * (1 + x * (1 - sigmoid(x))), curv_silu)

    def softplus(self, z):
        return self.elementwise(z, lambda x: np.logaddexp(0, x), sigmoid, curv_softplus)

    def rmsnorm(self, z, w, eps):
        sq = self.elementwise(z, np.square, lambda x: 2 * x, lambda lo, hi: (np.full_like(lo, 2.0), np.full_like(lo, 2.0)))
        n = z.c.shape[-1]
        s = self.linear(sq, np.full((1, n), 1.0))
        s = self._out(Z(s.c / n + eps, s.G / n, up(s.r / n + TAU * (np.abs(s.c) / n + s.rad / n + eps)), s.extra / n))
        inv = self.elementwise(s, lambda x: x ** -0.5, lambda x: -0.5 * x ** -1.5,
                               lambda lo, hi: widen(0.75 * hi ** -2.5, 0.75 * np.maximum(lo, eps) ** -2.5))
        # inv is one scalar per row: lift its radius (one column per row) so x·inv keeps it rank one
        # instead of d independent boxes |x_i|·r_inv.
        return self.scale(self.mul(z, self.lift(inv)), w)

    def ssm(self, delta, v, B, C, A, Dv, u):
        """y_t[c] = Σ_n h_t[c,n] C_t[n] + D_c u_t[c] with h_t = (exp(Δ_t A) ⊙ h_{t−1} + v_t B_t) + e_t, |e_t| < eps."""
        T, DI = delta.c.shape
        m = max(delta.m, v.m, B.m, C.m)
        eps = self.eps
        # A = −exp(A_log) is a float approximation: absorb its relative error into Δ for the exp path.
        dA_delta = Z(delta.c, delta.G, up(delta.r + TAU * np.abs(delta.c)), delta.extra)
        rD, rv, rB, rC = dA_delta.rad, v.rad, B.rad, C.rad
        dA = np.exp(delta.c[:, :, None] * A)
        h, E = np.zeros((T, DI, A.shape[1])), np.zeros((T, DI, A.shape[1]))
        hp, Ep = np.zeros_like(h[0]), np.zeros_like(h[0])
        hprev = np.zeros_like(h)
        for t in range(T):
            vb = v.c[t][:, None] * B.c[t][None, :]
            hprev[t] = hp
            h[t] = dA[t] * hp + vb
            E[t] = dA[t] * Ep + TAU * (dA[t] * np.abs(hp) + np.abs(vb) + np.abs(h[t]))
            hp, Ep = h[t], E[t]
        habs_prev = np.abs(hprev) + np.concatenate([np.zeros_like(E[:1]), E[:-1]])
        P = np.zeros((T, T) + h.shape[1:])
        for t in range(T):
            P[t, t] = 1.0
            for s in range(t - 1, -1, -1):
                P[t, s] = P[t, s + 1] * dA[s + 1]
        CP = C.c[:, None, None, :] * P  # (t, s, c, n)
        alpha = np.einsum("tscn,scn->tsc", CP, dA * A * hprev)
        beta = np.einsum("tscn,sn->tsc", CP, B.c)
        gamma = CP * v.c[None, :, :, None]
        y0 = np.einsum("tcn,tn->tc", h, C.c)
        G = (np.einsum("tsc,scm->tcm", alpha, pad(dA_delta.G, m)) + np.einsum("tsc,scm->tcm", beta, pad(v.G, m))
             + np.einsum("tcn,tnm->tcm", h, pad(C.G, m)))
        GB = pad(B.G, m)
        for t in range(T):
            for s in range(t + 1):
                G[t] += gamma[t, s] @ GB[s]
        aal, abe, aga, ah = np.abs(alpha), np.abs(beta), np.abs(gamma), np.abs(h)
        priv = (np.einsum("tsc,sc->tc", aal, dA_delta.r) + np.einsum("tsc,sc->tc", abe, v.r)
                + np.einsum("tscn,sn->tc", aga, B.r) + np.einsum("tcn,tn->tc", ah, C.r))
        rounding = eps * np.abs(CP).sum(axis=(1, 3))
        # Second-order remainder: Λ bounds |linear part of d_t|, Q bounds the rest.
        # Δ̃ ∈ [max(Δ − ρ, 0), Δ + ρ] (softplus > 0) and A < 0, so exp(AΔ̃) ≤ dA_hi = exp(A·max(Δ − ρ, 0)) ≤ 1.
        arho = np.abs(A)[None] * rD[:, :, None]
        dA_hi = up(np.exp(A[None] * np.maximum(delta.c - rD, 0)[:, :, None]))
        diff = dA_hi * np.minimum(arho, 1.0)  # |exp(AΔ̃) − exp(AΔ)|: mean value, or both in (0, dA_hi]
        remA = up(np.minimum(0.5 * arho * arho * dA_hi, diff + dA * arho))  # Taylor remainder of exp at AΔ
        Lam, Q = np.zeros_like(h), np.zeros_like(h)
        lp, qp = np.zeros_like(h[0]), np.zeros_like(h[0])
        for t in range(T):
            Lam[t] = up(dA[t] * lp + dA[t] * np.abs(A) * habs_prev[t] * rD[t][:, None]
                        + np.abs(v.c[t])[:, None] * rB[t][None, :] + np.abs(B.c[t])[None, :] * rv[t][:, None] + eps)
            Q[t] = up(dA[t] * qp + remA[t] * habs_prev[t] + diff[t] * (lp + qp) + rv[t][:, None] * rB[t][None, :])
            lp, qp = Lam[t], Q[t]
        rem = np.einsum("tcn,tn->tc", Q, np.abs(C.c)) + np.einsum("tcn,tn->tc", Lam + Q, rC)
        fp = TAU * (np.abs(y0) + np.einsum("tsc,sc->tc", aal, rD) + np.einsum("tsc,sc->tc", abe, rv)
                    + np.einsum("tscn,sn->tc", aga, rB) + np.einsum("tcn,tn->tc", ah, rC)
                    + np.einsum("tcn,tn->tc", ah, np.abs(C.c))) + np.einsum("tcn,tn->tc", E, np.abs(C.c) + rC)
        coef_err = np.einsum("tscn,scn->tsc", np.abs(CP), dA * np.abs(A) * np.concatenate([np.zeros_like(E[:1]), E[:-1]]))
        fp = fp + np.einsum("tsc,sc->tc", coef_err, rD)
        y = self._out(Z(y0, G, up(priv + rounding + rem + fp)))
        return self.add(y, self.scale(u, np.broadcast_to(Dv, u.c.shape)))


class PointOps:
    """Float64 point backend; the SSM state at each step is replaced by rounder(pre)."""

    def __init__(self, rounder):
        self.rounder = rounder

    linear = staticmethod(lambda x, W, b=None: x @ W.T + (0 if b is None else b))
    linear_lift = linear
    localbox = staticmethod(lambda z, m0: z)
    lift = staticmethod(lambda z: z)
    add = staticmethod(np.add)
    mul = staticmethod(np.multiply)
    scale = staticmethod(np.multiply)
    silu = staticmethod(lambda x: x * sigmoid(x))
    softplus = staticmethod(lambda x: np.logaddexp(0, x))

    @staticmethod
    def conv(x, k, b):
        T, K = x.shape[0], k.shape[1]
        return np.stack([b + sum(k[:, s] * x[t - K + 1 + s] for s in range(K) if t - K + 1 + s >= 0) for t in range(T)])

    @staticmethod
    def rmsnorm(x, w, eps):
        return x / np.sqrt((x * x).mean(-1, keepdims=True) + eps) * w

    def ssm(self, delta, v, B, C, A, Dv, u):
        h = np.zeros(A.shape)
        ys = []
        for t in range(delta.shape[0]):
            h = self.rounder(np.exp(delta[t][:, None] * A) * h + v[t][:, None] * B[t][None, :])
            ys.append(h @ C[t])
        return np.stack(ys) + Dv * u


def layer(ops, x, W, l, cfg):
    p = f"backbone.layers.{l}.mixer."
    DI, DS, R = cfg["intermediate_size"], cfg["state_size"], cfg["time_step_rank"]
    hin = ops.rmsnorm(x, W[f"backbone.layers.{l}.norm.weight"].astype(np.float64), float(cfg["layer_norm_epsilon"]))
    xz = ops.linear_lift(hin, W[p + "in_proj.weight"].astype(np.float64))
    u0, gate = xz[..., :DI], xz[..., DI:]
    u = ops.silu(ops.conv(u0, W[p + "conv1d.weight"][:, 0, :].astype(np.float64), W[p + "conv1d.bias"].astype(np.float64)))
    Wx = W[p + "x_proj.weight"].astype(np.float64)
    # Lifting u's radii (T·d_inner local columns) is tighter; lifting the 80-wide output fits larger T.
    proj = ops.linear_lift(u, Wx) if cfg.get("lift_xproj_input") else ops.lift(ops.linear(u, Wx))
    dtr, B, C = proj[..., :R], proj[..., R:R + DS], proj[..., R + DS:R + 2 * DS]
    delta = ops.softplus(ops.linear(dtr, W[p + "dt_proj.weight"].astype(np.float64), W[p + "dt_proj.bias"].astype(np.float64)))
    A = -np.exp(W[p + "A_log"].astype(np.float64))
    y = ops.ssm(delta, ops.mul(delta, u), B, C, A, W[p + "D"].astype(np.float64), u)
    y = ops.localbox(ops.mul(y, ops.silu(gate)), getattr(x, "m", 0))
    return ops.add(x, ops.linear_lift(y, W[p + "out_proj.weight"].astype(np.float64)))


def forward(ops, W, cfg, ids, start=None, log=None):
    E = W["backbone.embeddings.weight"].astype(np.float64)
    x = start(E[list(ids)]) if start else E[list(ids)]
    for l in range(cfg["num_hidden_layers"]):
        x = layer(ops, x, W, l, cfg)
        if log:
            log(l, x)
    return x


def rival_q(W, target):
    E = W["backbone.embeddings.weight"].astype(np.float64)
    g = W["backbone.norm_f.weight"].astype(np.float64)
    return (E[target] - E) * g


def layer_twopass(eps, x, W, l, cfg, chunk, buf):
    """One layer on a residual whose generators are kept exactly in buf (float32), updated in place:
    columns are independent, so each chunk's output overwrites its own input columns."""
    rec = ZOps(eps, "record")
    rep = ZOps(eps, "replay" if x.m else None)
    m, loss = x.m, 0.0
    gen_in = x.gen if m else 0.0  # before the in-place pass overwrites x's columns
    for j in range(0, m, chunk):
        e = min(j + chunk, m)
        rec.k = 0
        out = layer(rec, Z(x.c, buf[..., j:e].astype(np.float64), np.zeros_like(x.r)), W, l, cfg)
        buf[..., j:e] = out.G
        loss = loss + up(np.abs(out.G - buf[..., j:e]).sum(-1))
        del out
    rep.table = rec.acc
    out = layer(rep, Z(x.c, np.zeros(x.c.shape + (0,)), x.r, gen_in), W, l, cfg)
    n = out.m
    buf[..., m:m + n] = out.G
    loss = loss + up(np.abs(out.G - buf[..., m:m + n]).sum(-1))
    return Z(out.c, buf[..., :m + n], up(out.r + loss))


def forward_twopass(W, cfg, ids, eps, chunk=2048, log=None):
    c = W["backbone.embeddings.weight"].astype(np.float64)[list(ids)]
    L, T, DI = cfg["num_hidden_layers"], len(ids), cfg["intermediate_size"]
    buf = np.empty(c.shape + (L * T * DI,), dtype=np.float32)
    x = Z(c, buf[..., :0], np.zeros(c.shape))
    for l in range(L):
        x = layer_twopass(eps, x, W, l, cfg, chunk, buf)
        if log:
            log(l, x)
    return x


def margin_lower(q, z, chunk=8192):
    """Exact zonotope lower bound of q·x for each row of q (x a vector with float32 generators)."""
    spread = np.zeros(q.shape[0])
    for j in range(0, z.m, chunk):
        spread += np.abs(q @ z.G[:, j:j + chunk].astype(np.float64)).sum(-1)
    fp = TAU * (np.abs(q) @ (np.abs(z.c) + z.rad))
    return q @ z.c - up(spread + np.abs(q) @ z.r + fp)


def certify(W, cfg, ids, target, bits, chunk=2048, exact_cap=20000, refine=200, log=None):
    """Box-screen every rival, then bound exactly every rival the screen does not clear (up to
    exact_cap) and the `refine` lowest it does clear, so the reported worst bound is an exact one."""
    x = forward_twopass(W, cfg, ids, 2.0 ** -bits, chunk, log)[-1]
    q = np.delete(rival_q(W, target), target, axis=0)
    rivals = np.delete(np.arange(q.shape[0] + 1), target)
    centre = q @ x.c
    box = np.nan_to_num(centre - up(np.abs(q) @ x.rad + TAU * (np.abs(q) @ (np.abs(x.c) + x.rad))), nan=-np.inf)
    lower = box.copy()
    order = np.argsort(box)
    open_ = order[box[order] <= 0]
    exact = np.concatenate([open_[::-1][:exact_cap], order[open_.size:open_.size + refine]])
    if exact.size:
        lower[exact] = np.maximum(box[exact], np.nan_to_num(margin_lower(q[exact], x), nan=-np.inf))
    unchecked = np.setdiff1d(np.arange(rivals.size), exact)
    worst = int(np.argmin(lower))
    lowest = exact[np.argsort(lower[exact])[:5]] if exact.size else []
    return dict(bits=bits, target=target, accept=bool(lower.min() > 0),
                worst_rival=int(rivals[worst]), worst_lower=float(lower[worst]), worst_centre=float(centre[worst]),
                worst_is_exact=bool(worst in set(exact.tolist())),
                lowest_exact=[dict(rival=int(rivals[i]), centre=float(centre[i]), lower=float(lower[i])) for i in lowest],
                min_box_unchecked=float(box[unchecked].min()) if unchecked.size else None,
                screen_cleared=int(rivals.size - open_.size), exact_checked=int(exact.size),
                failing=int((lower <= 0).sum()), generators=int(x.m))


def main():
    from mamba_reference import load_safetensors
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("model_dir", type=Path)
    p.add_argument("--ids", type=int, nargs="+", required=True)
    p.add_argument("--target", type=int, required=True)
    p.add_argument("--bits", type=int, nargs="+", required=True)
    p.add_argument("--chunk", type=int, default=2048, help="generator columns per pass")
    p.add_argument("--lift-xproj-input", action="store_true",
                   help="lift x_proj's input radii (tighter, O(T^2) memory) instead of its output's")
    p.add_argument("--output", type=Path)
    a = p.parse_args()
    cfg = json.loads((a.model_dir / "config.json").read_text())
    cfg["lift_xproj_input"] = a.lift_xproj_input
    W = load_safetensors(a.model_dir / "model.safetensors")
    out = []
    for f in a.bits:
        res = certify(W, cfg, a.ids, a.target, f, a.chunk,
                      log=lambda l, x: print(f"f={f} layer {l}: max radius {x.rad.max():.3e}, m={x.m}", flush=True))
        print(json.dumps(res), flush=True)
        out.append(res)
        if a.output:
            a.output.write_text(json.dumps(dict(ids=a.ids, target=a.target, results=out), indent=1) + "\n")


if __name__ == "__main__":
    main()
