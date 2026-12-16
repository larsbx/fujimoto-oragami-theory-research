#!/usr/bin/env python3
"""Exact next-token decision certificates for a rounded affine context recurrence.

Semantics (charter obligation 1, first increment):
  lattice   step t uses the fixed-point lattice eps_t * Z with eps_t = 2^-frac_bits[t]
  rounding  faithful: R(x) is floor or ceil of x on that lattice, chosen freely per
            coordinate; this covers nearest-even, toward zero, up and down
  state     h_t = R(A h_{t-1} + B x_t + c), x_t = embedding[token_t], h_0 given
  readout   z = W h_T + u in exact rational arithmetic (no logit rounding)
  target    j = strict argmax of z on the nearest-even reference trajectory

Every faithful trajectory equals the unrounded nominal one plus sum_t A^(T-t) e_t
with |e_t,i| <= eps_t, so the margin to competitor k is m_k + sum_t G_kt . e_t with
G_kt = (W_j - W_k) A^(T-t). Its exact minimum over that box is
m_k - sum_t eps_t |G_kt|_1, the correlated width.

Decision: accept when every lower bound is positive; refuse when an exactly replayed
floor/ceil witness gives z_k >= z_j for some k != j; otherwise unresolved, naming each
open competitor with its enclosure [lower, realized]. Out of scope and refused at
load time: softmax, normalisation, nonlinear gates, overflow and logit rounding.
"""
from __future__ import annotations

import argparse
import json
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import ceil, floor
from pathlib import Path

INSTANCE_SCHEMA = "context-certificate-instance/v1"
SCHEMA = "context-certificate/v1"
BASE = "f55215556db2f0ce2e360447fae0924a7a35d931"
MATRICES = ("A", "B", "W", "embedding")
VECTORS = ("c", "u", "h0")


# ---------- exact data ----------

def q(x) -> Q:
    return Q(x) if isinstance(x, (int, Q)) else Q(str(x))


def qs(x: Q) -> str:
    return str(x)


def digest(obj) -> str:
    return sha256(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def mat_vec(M, v):
    return tuple(sum((a * b for a, b in zip(row, v)), Q(0)) for row in M)


def vec_mat(v, M):
    return tuple(sum((v[i] * M[i][j] for i in range(len(v))), Q(0)) for j in range(len(M[0])))


def add(*vs):
    return tuple(sum(xs, Q(0)) for xs in zip(*vs))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), Q(0))


def l1(v):
    return sum((abs(x) for x in v), Q(0))


class Instance:
    """A literal, validated instance. Construction refuses anything outside the model class."""

    def __init__(self, raw: dict):
        if raw.get("schema") != INSTANCE_SCHEMA:
            raise ValueError(f"unsupported instance schema {raw.get('schema')!r}")
        extra = set(raw) - {"schema", "name", "synthetic", "note", "tokens", "frac_bits",
                            *MATRICES, *VECTORS}
        if extra:
            raise ValueError(f"out-of-scope instance keys refused: {sorted(extra)}")
        self.raw = raw
        self.A, self.B, self.W, self.E = (tuple(tuple(map(q, r)) for r in raw[k]) for k in MATRICES)
        self.c, self.u, self.h0 = (tuple(map(q, raw[k])) for k in VECTORS)
        self.tokens = tuple(int(t) for t in raw["tokens"])
        self.bits = tuple(int(f) for f in raw["frac_bits"])
        d, m, V = len(self.A), len(self.B[0]), len(self.W)
        shapes = [all(len(r) == d for r in self.A), len(self.B) == d, len(self.c) == d,
                  all(len(r) == m for r in self.B), all(len(r) == d for r in self.W),
                  len(self.u) == V, len(self.h0) == d, all(len(r) == m for r in self.E),
                  V >= 2, len(self.tokens) == len(self.bits) >= 1,
                  all(0 <= t < len(self.E) for t in self.tokens), all(f >= 0 for f in self.bits)]
        if not all(shapes):
            raise ValueError("inconsistent instance shapes")
        self.d, self.V, self.T = d, V, len(self.tokens)
        self.eps = tuple(Q(1, 2 ** f) for f in self.bits)
        self.drive = tuple(add(mat_vec(self.B, self.E[t]), self.c) for t in self.tokens)
        if any((x / self.eps[0]).denominator != 1 for x in self.h0):
            raise ValueError("h0 must lie on the first step's lattice")

    @property
    def sha256(self) -> str:
        return digest(self.raw)

    def pre(self, t, h):
        return add(mat_vec(self.A, h), self.drive[t])

    def logits(self, h):
        return add(mat_vec(self.W, h), self.u)


# ---------- rounding and replay ----------

def lattice_floor(x: Q, eps: Q) -> Q:
    return floor(x / eps) * eps


def lattice_ceil(x: Q, eps: Q) -> Q:
    return ceil(x / eps) * eps


def nearest_even(x: Q, eps: Q) -> Q:
    return round(x / eps) * eps  # Fraction.__round__ ties to even


def choose(x: Q, eps: Q, bit: str) -> Q:
    if bit == "floor":
        return lattice_floor(x, eps)
    if bit == "ceil":
        return lattice_ceil(x, eps)
    raise ValueError(f"not a faithful rounding choice: {bit!r}")


def replay(inst: Instance, witness):
    """Run a trajectory whose rounding at step t, coordinate i is witness[t][i]."""
    if len(witness) != inst.T or any(len(w) != inst.d for w in witness):
        raise ValueError("witness shape does not match the instance")
    h = inst.h0
    for t, bits in enumerate(witness):
        h = tuple(choose(x, inst.eps[t], b) for x, b in zip(inst.pre(t, h), bits))
    return h


def reference(inst: Instance):
    h = inst.h0
    for t in range(inst.T):
        h = tuple(nearest_even(x, inst.eps[t]) for x in inst.pre(t, h))
    return h


def strict_argmax(z):
    top = max(z)
    winners = [i for i, x in enumerate(z) if x == top]
    return winners[0] if len(winners) == 1 else None


# ---------- correlated width ----------

def nominal(inst: Instance):
    h = inst.h0
    for t in range(inst.T):
        h = inst.pre(t, h)
    return h


def powers(A, n):
    d = len(A)
    out = [tuple(tuple(Q(int(i == j)) for j in range(d)) for i in range(d))]
    for _ in range(n):
        P = out[-1]
        out.append(tuple(tuple(sum((P[i][k] * A[k][j] for k in range(d)), Q(0))
                               for j in range(d)) for i in range(d)))
    return out


def gains(inst: Instance, w):
    """G_t = w A^(T-1-t) for the error injected at (0-indexed) step t."""
    P = powers(inst.A, inst.T)
    return [vec_mat(w, P[inst.T - 1 - t]) for t in range(inst.T)]


def interval_width(inst: Instance, w):
    """Uncorrelated baseline: propagate a radius vector through |A|, then |w|."""
    r = tuple(Q(0) for _ in range(inst.d))
    absA = tuple(tuple(abs(x) for x in row) for row in inst.A)
    for t in range(inst.T):
        r = add(mat_vec(absA, r), (inst.eps[t],) * inst.d)
    return dot(tuple(abs(x) for x in w), r)


def greedy_witness(inst: Instance, G):
    """Choose floor where the gain is positive and ceil otherwise, replayed step by step."""
    return [["floor" if g > 0 else "ceil" for g in Gt] for Gt in G]


def margin(inst: Instance, h, j, k):
    z = inst.logits(h)
    return z[j] - z[k]


def evaluate(inst: Instance) -> dict:
    zr = inst.logits(reference(inst))
    j = strict_argmax(zr)
    if j is None:
        raise ValueError("reference trajectory has tied logits; no target to certify")
    h_nom = nominal(inst)
    competitors, open_, refuted = [], [], None
    for k in range(inst.V):
        if k == j:
            continue
        w = sub(inst.W[j], inst.W[k])
        m_hat = dot(w, h_nom) + inst.u[j] - inst.u[k]
        G = gains(inst, w)
        width = sum((e * l1(g) for e, g in zip(inst.eps, G)), Q(0))
        row = dict(k=k, nominal_margin=qs(m_hat), width=qs(width), lower=qs(m_hat - width),
                   interval_width=qs(interval_width(inst, w)))
        if m_hat - width <= 0:
            wit = greedy_witness(inst, G)
            realized = margin(inst, replay(inst, wit), j, k)
            row.update(realized=qs(realized), witness=wit)
            if realized <= 0 and refuted is None:
                refuted = k
            elif realized > 0:
                open_.append(k)
        competitors.append(row)
    decision = "refuse" if refuted is not None else ("unresolved" if open_ else "accept")
    return dict(schema=SCHEMA, source_base=BASE, instance_sha256=inst.sha256,
                instance_name=inst.raw.get("name"), synthetic=bool(inst.raw.get("synthetic")),
                semantics="faithful-fixed-point/v1", target=j,
                reference_logits=[qs(x) for x in zr], decision=decision,
                refuting_competitor=refuted, open_competitors=open_, competitors=competitors)


# ---------- exhaustive oracle (tests only; exponential in d*T) ----------

def exhaustive_min_margins(inst: Instance, j: int, limit: int = 1 << 16):
    if 2 ** (inst.d * inst.T) > limit:
        raise ValueError("instance too large for exhaustive enumeration")
    best = {k: None for k in range(inst.V) if k != j}
    for flat in product(("floor", "ceil"), repeat=inst.d * inst.T):
        wit = [flat[t * inst.d:(t + 1) * inst.d] for t in range(inst.T)]
        z = inst.logits(replay(inst, wit))
        for k in best:
            m = z[j] - z[k]
            best[k] = m if best[k] is None else min(best[k], m)
    return best


# ---------- Lean export ----------

def lean_rat(x: Q) -> str:
    return f"({x.numerator} : ℚ)" if x.denominator == 1 else f"(({x.numerator} : ℚ) / {x.denominator})"


def lean_vec(v) -> str:
    return "![" + ", ".join(lean_rat(x) for x in v) + "]"


def lean_mat(M) -> str:
    return "!![" + "; ".join(", ".join(lean_rat(x) for x in row) for row in M) + "]"


def lean_witness(inst: Instance, cert: dict) -> str:
    """Kernel-checked replay of the accept or refuse verdict for this literal instance."""
    j, ns = cert["target"], "Fujimoto.ContextCertificate"
    drive = "fun t => " + "".join(
        f"if t = {t} then {lean_vec(inst.drive[t])} else " for t in range(inst.T - 1)
    ) + lean_vec(inst.drive[-1])
    eps = "fun t => " + "".join(
        f"if t = {t} then {lean_rat(inst.eps[t])} else " for t in range(inst.T - 1)
    ) + lean_rat(inst.eps[-1])
    head = ["import FujimotoOrigami.ContextCertificate", "import Mathlib.LinearAlgebra.Matrix.Notation",
            f"-- Instance {cert['instance_sha256']}; decision {cert['decision']}",
            f"open {ns} Matrix", "", "namespace Witness", "",
            f"def A : Matrix (Fin {inst.d}) (Fin {inst.d}) ℚ := {lean_mat(inst.A)}",
            f"def W : Matrix (Fin {inst.V}) (Fin {inst.d}) ℚ := {lean_mat(inst.W)}",
            f"def u : Fin {inst.V} → ℚ := {lean_vec(inst.u)}",
            f"def h0 : Fin {inst.d} → ℚ := {lean_vec(inst.h0)}",
            f"def b : ℕ → Fin {inst.d} → ℚ := {drive}",
            f"def ε : ℕ → ℚ := {eps}", ""]
    if cert["decision"] == "accept":
        body = [f"theorem accepted (h : ℕ → Fin {inst.d} → ℚ) (h_zero : h 0 = h0)",
                f"    (hstep : ∀ t < {inst.T}, Faithful (ε t) (A *ᵥ h t + b t) (h (t + 1))) :",
                f"    ∀ k : Fin {inst.V}, k ≠ {j} → W k ⬝ᵥ h {inst.T} + u k < W {j} ⬝ᵥ h {inst.T} + u {j} :=",
                f"  accept_of_check A b ε W u h0 {inst.T} {j} (by decide +kernel) h h_zero hstep"]
    elif cert["decision"] == "refuse":
        k = cert["refuting_competitor"]
        wit = next(r for r in cert["competitors"] if r["k"] == k)["witness"]
        bits = "fun t => " + "".join(
            f"if t = {t} then ![{', '.join('true' if c == 'ceil' else 'false' for c in wit[t])}] else "
            for t in range(inst.T - 1)
        ) + f"![{', '.join('true' if c == 'ceil' else 'false' for c in wit[-1])}]"
        body = [f"def choice : ℕ → Fin {inst.d} → Bool := {bits}", "",
                f"theorem refused : ∃ h : ℕ → Fin {inst.d} → ℚ, h 0 = h0 ∧",
                f"    (∀ t < {inst.T}, Faithful (ε t) (A *ᵥ h t + b t) (h (t + 1))) ∧",
                f"    ({k} : Fin {inst.V}) ≠ {j} ∧ W {j} ⬝ᵥ h {inst.T} + u {j} ≤ W {k} ⬝ᵥ h {inst.T} + u {k} :=",
                f"  refuse_of_replay A b ε W u h0 {inst.T} {j} {k} choice (by decide) (by decide +kernel)"]
    else:
        raise ValueError("an unresolved decision has no kernel witness")
    return "\n".join(head + body + ["", "end Witness", ""])


# ---------- CLI ----------

def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("instance", type=Path)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--lean-output", type=Path)
    a = p.parse_args()
    inst = Instance(json.loads(a.instance.read_text()))
    cert = evaluate(inst)
    a.output.write_text(json.dumps(cert, indent=1) + "\n")
    if a.lean_output and cert["decision"] != "unresolved":
        a.lean_output.write_text(lean_witness(inst, cert))
    open_ = ", ".join(map(str, cert["open_competitors"])) or "none"
    print(f"{inst.raw.get('name')}: target {cert['target']}, decision {cert['decision']}, open {open_}")


if __name__ == "__main__":
    main()
