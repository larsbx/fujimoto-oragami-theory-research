#!/usr/bin/env python3
"""Rigorous replay of an all-layer rounding witness for Mamba-130m in Arb ball arithmetic.

Semantics: the real-valued model (exact exp, log, sqrt, sigmoid; weights and the norm
epsilon are their float32/float64 values, which are exact dyadic rationals), in which
every layer's SSM state is rounded at every prompt step onto 2^-f Z.

A witness gives a direction per state coordinate (floor or ceil). The replay encloses
each pre-rounding value x in an Arb ball, picks the lattice value v in that direction
from the ball's midpoint, and requires the whole ball to lie in (v - eps, v + eps). Any
lattice point within distance < eps of x is floor(x) or ceil(x), so the replayed
trajectory is faithful whatever x is inside its ball. If a direction cannot be honoured
(the ball straddles a lattice point) the other neighbour is tried and counted; if
neither fits, the replay fails. The witness refutes the target iff the final margin
ball (L_j - L_k) . (g * r_T) lies entirely at or below 0 (the final RMSNorm is a positive
scale).

Usage: mamba_allayer_replay.py MODEL_DIR WITNESS.npz --ids ... --bits F --target J --rival K
Ball radii grow ~2^10 per layer (dependency blow-up, as in box propagation), so
24 layers need ~600 bits of working precision. Requires python-flint (Arb), not a CI dependency.
"""
import argparse
import json
from pathlib import Path

import numpy as np
from flint import arb, arb_mat, ctx

from mamba_reference import load_safetensors

PREC = 768


def mat(M):
    M = np.asarray(M, dtype=np.float64)
    return arb_mat([[arb(float(v)) for v in row] for row in M])


def silu(x):
    return x / (1 + (-x).exp())


def softplus(x):
    return (1 + x.exp()).log()


def replay(model_dir: Path, witness: Path, ids, f, j, k, prec=PREC):
    ctx.prec = prec
    cfg = json.loads((model_dir / "config.json").read_text())
    W = load_safetensors(model_dir / "model.safetensors")
    NL, DI, DS, R = cfg["num_hidden_layers"], cfg["intermediate_size"], cfg["state_size"], cfg["time_step_rank"]
    eps_norm = arb(float(cfg["layer_norm_epsilon"]))
    eps = arb(1) / (2 ** f)
    T = len(ids)
    with np.load(witness) as d:
        dirs = [np.unpackbits(d[f"l{l}"])[:T * DI * DS].reshape(T, DI, DS).astype(bool) for l in range(NL)]
    E = W["backbone.embeddings.weight"]
    x = [[arb(float(v)) for v in E[i]] for i in ids]  # T x 768
    overridden, worst_slack = 0, None

    def rmsnorm(row, w):
        s = sum((v * v for v in row), arb(0)) / len(row) + eps_norm
        inv = 1 / s.sqrt()
        return [v * inv * float(wi) for v, wi in zip(row, w)]

    for l in range(NL):
        p = f"backbone.layers.{l}.mixer."
        hin = arb_mat([rmsnorm(row, W[f"backbone.layers.{l}.norm.weight"]) for row in x])
        xz = hin * mat(W[p + "in_proj.weight"]).transpose()
        u = [[xz[t, c] for c in range(DI)] for t in range(T)]
        gate = [[xz[t, DI + c] for c in range(DI)] for t in range(T)]
        kconv, bconv = W[p + "conv1d.weight"][:, 0, :], W[p + "conv1d.bias"]
        K = kconv.shape[1]
        conv = [[sum((u[t - K + 1 + s][c] * float(kconv[c, s]) for s in range(K) if t - K + 1 + s >= 0), arb(0))
                 + float(bconv[c]) for c in range(DI)] for t in range(T)]
        u = [[silu(v) for v in row] for row in conv]
        proj = arb_mat(u) * mat(W[p + "x_proj.weight"]).transpose()
        dtm = arb_mat([[proj[t, i] for i in range(R)] for t in range(T)]) * mat(W[p + "dt_proj.weight"]).transpose()
        bias = W[p + "dt_proj.bias"]
        delta = [[softplus(dtm[t, c] + float(bias[c])) for c in range(DI)] for t in range(T)]
        Bm = [[proj[t, R + n] for n in range(DS)] for t in range(T)]
        Cm = [[proj[t, R + DS + n] for n in range(DS)] for t in range(T)]
        A = [[-(arb(float(v)).exp()) for v in row] for row in W[p + "A_log"]]
        Dv = W[p + "D"]
        h = [[arb(0)] * DS for _ in range(DI)]
        ys = []
        for t in range(T):
            dt_l = dirs[l][t]
            y = []
            for c in range(DI):
                dc, uc = delta[t][c], u[t][c]
                row = []
                acc = arb(0)
                for n in range(DS):
                    pre = (dc * A[c][n]).exp() * h[c][n] + dc * Bm[t][n] * uc
                    base = (pre.mid() / eps).floor() * eps
                    first, second = (base + eps, base) if dt_l[c, n] else (base, base + eps)
                    for v, alt in ((first, False), (second, True)):
                        slack = eps - abs(v - pre)
                        if slack > 0:
                            overridden += alt
                            lo = slack.lower()
                            worst_slack = lo if worst_slack is None or lo < worst_slack else worst_slack
                            break
                    else:
                        raise SystemExit(f"replay failed: layer {l} step {t} coord ({c},{n}) straddles the lattice (ball {pre}); raise --prec")
                    row.append(v)
                    acc += v * Cm[t][n]
                h[c] = row
                y.append((acc + float(Dv[c]) * uc) * silu(gate[t][c]))
            ys.append(y)
        out = arb_mat(ys) * mat(W[p + "out_proj.weight"]).transpose()
        x = [[x[t][i] + out[t, i] for i in range(len(x[t]))] for t in range(T)]
        print(f"layer {l}: max radius {max(float(v.rad()) for row in x for v in row):.3e}", flush=True)
    g, L = W["backbone.norm_f.weight"], E
    r = x[-1]
    margin = sum(((arb(float(L[j][i])) - float(L[k][i])) * float(g[i]) * r[i] for i in range(len(r))), arb(0))
    return dict(f=f, target=j, rival=k, margin_mid=float(margin.mid()), margin_rad=float(margin.rad()),
                refuted=bool(margin <= 0), overridden_directions=overridden,
                min_rounding_slack=float(worst_slack) if worst_slack is not None else None, precision_bits=prec, final_x_radius=float(max(v.rad() for v in x[-1])))


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("model_dir", type=Path)
    p.add_argument("witness", type=Path)
    p.add_argument("--ids", type=int, nargs="+", required=True)
    p.add_argument("--bits", type=int, required=True)
    p.add_argument("--target", type=int, required=True)
    p.add_argument("--rival", type=int, required=True)
    p.add_argument("--prec", type=int, default=PREC, help="Arb working precision in bits")
    p.add_argument("--output", type=Path)
    a = p.parse_args()
    res = replay(a.model_dir, a.witness, a.ids, a.bits, a.target, a.rival, a.prec)
    print(json.dumps(res))
    if a.output:
        a.output.write_text(json.dumps(res, indent=1) + "\n")


if __name__ == "__main__":
    main()
