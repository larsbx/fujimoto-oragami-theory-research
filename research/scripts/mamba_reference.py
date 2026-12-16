#!/usr/bin/env python3
"""Float64 NumPy forward pass of MambaForCausalLM (Hugging Face layout) and last-layer extraction.

This is the declared, uncertified extraction step for context_certificate_ssm.py. It reads
safetensors directly (no PyTorch), computes every layer unrounded in float64 and exports the
last layer's SSM recurrence and readout as literal float64 arrays. Cross-checked against the
Transformers implementation: identical argmax, max logit difference 2e-5 (Transformers
computes RMSNorm statistics in float32).

Usage: mamba_reference.py MODEL_DIR --ids 510 5347 ... --prompt TEXT --out-npz X.npz --out-meta X.json
"""
import json, struct
import numpy as np

DT = {"F32": np.float32, "F16": np.float16, "F64": np.float64}

def load_safetensors(path):
    with open(path, "rb") as f:
        n = struct.unpack("<Q", f.read(8))[0]
        header = json.loads(f.read(n))
        base = 8 + n
        out = {}
        for name, meta in header.items():
            if name == "__metadata__":
                continue
            a, b = meta["data_offsets"]
            f.seek(base + a)
            out[name] = np.frombuffer(f.read(b - a), dtype=DT[meta["dtype"]]).reshape(meta["shape"])
    return out

def silu(x): return x / (1 + np.exp(-x))
def softplus(x): return np.where(x > 20, x, np.log1p(np.exp(np.minimum(x, 20))))
def rms(x, w, eps): return x / np.sqrt((x * x).mean(-1, keepdims=True) + eps) * w

class Mamba:
    def __init__(self, weights, cfg):
        self.w = {k: v.astype(np.float64) for k, v in weights.items()}
        self.cfg = cfg
        self.L = self.w.get("lm_head.weight", self.w["backbone.embeddings.weight"])

    def mixer(self, i, x, keep=False):
        p = f"backbone.layers.{i}.mixer."; w = self.w; c = self.cfg
        T = x.shape[0]; di, ds, r = c["intermediate_size"], c["state_size"], c["time_step_rank"]
        xz = x @ w[p + "in_proj.weight"].T
        u, gate = xz[:, :di], xz[:, di:]
        k = w[p + "conv1d.weight"][:, 0, :]  # (di, K)
        K = k.shape[1]
        up = np.vstack([np.zeros((K - 1, di)), u])
        conv = np.stack([(up[t:t + K] * k.T).sum(0) for t in range(T)]) + w[p + "conv1d.bias"]
        u = silu(conv)
        proj = u @ w[p + "x_proj.weight"].T
        dt, B, C = proj[:, :r], proj[:, r:r + ds], proj[:, r + ds:]
        delta = softplus(dt @ w[p + "dt_proj.weight"].T + w[p + "dt_proj.bias"])
        A = -np.exp(w[p + "A_log"])
        h = np.zeros((di, ds)); ys = []; Abar, drive = [], []
        for t in range(T):
            a = np.exp(delta[t][:, None] * A)
            b = delta[t][:, None] * B[t][None, :] * u[t][:, None]
            h = a * h + b
            ys.append(h @ C[t] + w[p + "D"] * u[t])
            if keep: Abar.append(a); drive.append(b)
        y = np.stack(ys) * silu(gate)
        out = y @ w[p + "out_proj.weight"].T
        if keep:
            return out, dict(Abar=np.stack(Abar), drive=np.stack(drive), C=C[-1], Du=w[p + "D"] * u[-1],
                             gate=silu(gate[-1]), Wout=w[p + "out_proj.weight"])
        return out

    def forward(self, ids, keep_last=False):
        c = self.cfg; eps = c["layer_norm_epsilon"]; n = c["num_hidden_layers"]
        x = self.w["backbone.embeddings.weight"][ids]
        extra = None
        for i in range(n):
            last = keep_last and i == n - 1
            res = x
            h = rms(x, self.w[f"backbone.layers.{i}.norm.weight"], eps)
            o = self.mixer(i, h, keep=last)
            if last:
                o, extra = o; extra["resid"] = res[-1]
            x = res + o
        logits = rms(x, self.w["backbone.norm_f.weight"], eps) @ self.L.T
        if extra is not None:
            extra.update(g=self.w["backbone.norm_f.weight"], L=self.L)
        return logits, extra


def file_sha256(path):
    import hashlib
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def main():
    import argparse
    from pathlib import Path
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("model_dir", type=Path)
    p.add_argument("--ids", type=int, nargs="+", required=True)
    p.add_argument("--prompt", required=True)
    p.add_argument("--out-npz", type=Path, required=True)
    p.add_argument("--out-meta", type=Path, required=True)
    a = p.parse_args()
    cfg = json.loads((a.model_dir / "config.json").read_text())
    model = Mamba(load_safetensors(a.model_dir / "model.safetensors"), cfg)
    logits, ex = model.forward(np.array(a.ids), keep_last=True)
    arrays = {k: ex[k] for k in ("Abar", "drive", "C", "Du", "gate", "resid")}
    arrays.update({k: ex[k].astype(np.float32) for k in ("Wout", "g", "L")})  # exact float32 weights
    np.savez(a.out_npz, **arrays)
    meta = dict(model="state-spaces/mamba-130m-hf", license="apache-2.0",
                model_sha256=file_sha256(a.model_dir / "model.safetensors"),
                config_sha256=file_sha256(a.model_dir / "config.json"),
                extraction_sha256=file_sha256(__file__), prompt=a.prompt, ids=a.ids,
                layer=cfg["num_hidden_layers"] - 1, float_argmax=int(logits[-1].argmax()))
    a.out_meta.write_text(json.dumps(meta, indent=1) + "\n")
    print(json.dumps(meta))


if __name__ == "__main__":
    main()
