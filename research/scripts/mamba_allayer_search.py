#!/usr/bin/env python3
"""All-layer state rounding in Mamba-130m: first-order widths and adversarial witnesses.

Every layer's SSM state is rounded faithfully onto 2^-f Z at every prompt step. Later
layers depend nonlinearly on earlier states, so this script produces only:

  * the first-order (linearised) width of each rival's margin, by backpropagation to
    the injected state errors of all 24 layers: an estimate, not a bound;
  * a candidate refuting rounding per rival: floor where the margin's gradient along
    the current rounded trajectory is positive, ceil otherwise, iterated
    (straight-through), keeping the lowest float margin.

Witnesses are certified, or not, by mamba_allayer_replay.py in exact ball arithmetic.
Requires PyTorch (not a CI dependency).

Usage: mamba_allayer_search.py MODEL_DIR --ids ... --bits 14 15 16 --out-dir DIR
"""
import argparse
import json
from pathlib import Path

import numpy as np
import torch

from mamba_reference import load_safetensors

torch.set_default_dtype(torch.float64)
F = torch.nn.functional


class Model:
    def __init__(self, model_dir: Path):
        self.cfg = json.loads((model_dir / "config.json").read_text())
        self.W = {k: torch.tensor(v.astype(np.float64)) for k, v in
                  load_safetensors(model_dir / "model.safetensors").items()}
        c = self.cfg
        self.NL, self.DI, self.DS, self.R = c["num_hidden_layers"], c["intermediate_size"], c["state_size"], c["time_step_rank"]
        self.eps_norm = c["layer_norm_epsilon"]
        self.L = self.W["backbone.embeddings.weight"]

    def rms(self, x, w):
        return x / torch.sqrt((x * x).mean(-1, keepdim=True) + self.eps_norm) * w

    def forward(self, ids, step=None):
        """step(l, t, pre) -> post-rounding state; None leaves the state unrounded. Returns r_T."""
        W, T = self.W, len(ids)
        x = self.L[ids]
        for l in range(self.NL):
            p = f"backbone.layers.{l}.mixer."
            xz = self.rms(x, W[f"backbone.layers.{l}.norm.weight"]) @ W[p + "in_proj.weight"].T
            u, gate = xz[:, :self.DI], xz[:, self.DI:]
            k = W[p + "conv1d.weight"][:, 0, :]
            up = torch.cat([torch.zeros(k.shape[1] - 1, self.DI), u])
            u = F.silu(torch.stack([(up[t:t + k.shape[1]] * k.T).sum(0) for t in range(T)]) + W[p + "conv1d.bias"])
            proj = u @ W[p + "x_proj.weight"].T
            dt, B, C = proj[:, :self.R], proj[:, self.R:self.R + self.DS], proj[:, self.R + self.DS:]
            delta = F.softplus(dt @ W[p + "dt_proj.weight"].T + W[p + "dt_proj.bias"])
            A = -torch.exp(W[p + "A_log"])
            h, ys = torch.zeros(self.DI, self.DS), []
            for t in range(T):
                h = torch.exp(delta[t][:, None] * A) * h + delta[t][:, None] * B[t][None, :] * u[t][:, None]
                if step is not None:
                    h = step(l, t, h)
                ys.append(h @ C[t] + W[p + "D"] * u[t])
            x = x + (torch.stack(ys) * F.silu(gate)) @ W[p + "out_proj.weight"].T
        return x[-1]

    def readout(self, j):
        """a_k = (L_j - L_k) * g: margin_k has the sign of a_k . r_T (RMSNorm is a positive scale)."""
        return (self.L[j] - self.L) * self.W["backbone.norm_f.weight"]


def first_order(model, ids, a_k):
    """Sum over all injected state errors of |d margin / d e|, i.e. the width per unit eps."""
    T = len(ids)
    inj = [torch.zeros(T, model.DI, model.DS, requires_grad=True) for _ in range(model.NL)]
    r = model.forward(ids, step=lambda l, t, h: h + inj[l][t])
    grads = torch.autograd.grad(a_k @ r, inj)
    return [float(g.abs().sum()) for g in grads]


def adversarial(model, ids, a_k, eps, rounds=4):
    """Straight-through greedy: directions[l][t] in {0 floor, 1 ceil}; returns best directions and float margin."""
    T = len(ids)
    dirs = [torch.zeros(T, model.DI, model.DS, dtype=torch.bool) for _ in range(model.NL)]
    best = (None, float("inf"))
    for _ in range(rounds):
        inj = [torch.zeros(T, model.DI, model.DS, requires_grad=True) for _ in range(model.NL)]

        def step(l, t, pre):
            lo = torch.floor(pre / eps) * eps
            post = torch.where(dirs[l][t], torch.where(lo == pre, lo, lo + eps), lo)
            return pre + (post - pre).detach() + inj[l][t]

        m = a_k @ model.forward(ids, step)
        mv = float(m.detach())
        if mv < best[1]:
            best = ([d.clone() for d in dirs], mv)
        grads = torch.autograd.grad(m, inj)
        dirs = [g < 0 for g in grads]  # ceil where raising the state lowers the margin
    return best


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("model_dir", type=Path)
    p.add_argument("--ids", type=int, nargs="+", required=True)
    p.add_argument("--bits", type=int, nargs="+", required=True)
    p.add_argument("--rivals", type=int, default=8, help="smallest-margin rivals to attack")
    p.add_argument("--out-dir", type=Path, required=True)
    a = p.parse_args()
    a.out_dir.mkdir(parents=True, exist_ok=True)
    model = Model(a.model_dir)
    ids = a.ids
    with torch.no_grad():
        r0 = model.forward(ids)
        z0 = model.rms(r0, model.W["backbone.norm_f.weight"]) @ model.L.T
    j = int(z0.argmax())
    A = model.readout(j)
    m0 = A @ r0
    order = [int(k) for k in torch.argsort(m0) if int(k) != j][:a.rivals]
    summary = dict(ids=ids, target=j, rivals=[])
    for k in order:
        widths = first_order(model, ids, A[k])
        summary["rivals"].append(dict(k=k, nominal=float(m0[k]), width_per_eps=sum(widths),
                                      per_layer=widths, first_order_bits=float(np.log2(sum(widths) / float(m0[k])))))
    summary["first_order_bits"] = max(r["first_order_bits"] for r in summary["rivals"])
    summary["witnesses"] = []
    for f in a.bits:
        eps = 2.0 ** -f
        for k in order:
            dirs, m = adversarial(model, ids, A[k], eps)
            entry = dict(f=f, k=k, float_margin=m)
            if m <= 0:
                path = a.out_dir / f"witness-f{f}-k{k}.npz"
                np.savez_compressed(path, **{f"l{l}": np.packbits(d.numpy().ravel()) for l, d in enumerate(dirs)})
                entry["witness"] = path.name
            summary["witnesses"].append(entry)
            print(json.dumps(entry), flush=True)
            if m <= 0:
                break
    (a.out_dir / "search.json").write_text(json.dumps(summary, indent=1) + "\n")
    print(f"target {j}; first-order bits {summary['first_order_bits']:.2f}")


if __name__ == "__main__":
    main()
