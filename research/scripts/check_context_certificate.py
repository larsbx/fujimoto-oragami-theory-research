#!/usr/bin/env python3
"""Independent checker for context-certificate/v1 reports.

Usage: check_context_certificate.py REPORT.json INSTANCE.json

Shares no code with context_certificate.py. It re-derives every number from the
literal instance: sensitivities by the backward recurrence g_(T-1) = w,
g_(t-1) = g_t A (not by matrix powers), nearest-even by an explicit tie rule, and
every witness by exact replay. It rejects any report whose decision does not
follow from those numbers.
"""
import json
import sys
from fractions import Fraction
from hashlib import sha256
from math import floor

EXPECTED_BASE = "f55215556db2f0ce2e360447fae0924a7a35d931"
REPORT_KEYS = {"schema", "source_base", "instance_sha256", "instance_name", "synthetic",
               "semantics", "target", "reference_logits", "decision", "refuting_competitor",
               "open_competitors", "competitors"}


class Rejected(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Rejected(msg)


def F(x):
    return Fraction(str(x))


def apply(M, v):
    return [sum((F(0) + a * b for a, b in zip(row, v)), F(0)) for row in M]


def nearest_even(x, step):
    y = x / step
    lo = floor(y)
    frac = y - lo
    n = lo + 1 if frac > Fraction(1, 2) or (frac == Fraction(1, 2) and lo % 2) else lo
    return n * step


def round_choice(x, step, bit):
    y = x / step
    lo = floor(y)
    if bit == "floor":
        return lo * step
    if bit == "ceil":
        return (lo if y == lo else lo + 1) * step
    raise Rejected(f"witness entry {bit!r} is not a faithful rounding")


def check(report, raw):
    need(set(report) == REPORT_KEYS, f"report keys {sorted(set(report) ^ REPORT_KEYS)} differ")
    need(report["schema"] == "context-certificate/v1", "wrong report schema")
    need(report["semantics"] == "faithful-fixed-point/v1", "wrong semantics")
    need(report["source_base"] == EXPECTED_BASE, "stale or foreign source base")
    blob = json.dumps(raw, sort_keys=True, separators=(",", ":")).encode()
    need(report["instance_sha256"] == sha256(blob).hexdigest(), "instance hash mismatch")
    need(report["synthetic"] == bool(raw.get("synthetic")), "synthetic flag misreported")
    need(raw["schema"] == "context-certificate-instance/v1", "wrong instance schema")

    A = [[F(x) for x in r] for r in raw["A"]]
    B = [[F(x) for x in r] for r in raw["B"]]
    W = [[F(x) for x in r] for r in raw["W"]]
    E = [[F(x) for x in r] for r in raw["embedding"]]
    c, u, h0 = ([F(x) for x in raw[k]] for k in ("c", "u", "h0"))
    steps = [Fraction(1, 2 ** int(f)) for f in raw["frac_bits"]]
    tokens = [int(t) for t in raw["tokens"]]
    d, V, T = len(A), len(W), len(tokens)
    need(T == len(steps) and T >= 1, "token and precision schedules differ")
    drive = [[x + y for x, y in zip(apply(B, E[t]), c)] for t in tokens]

    def run(rounder):
        h = list(h0)
        for t in range(T):
            h = [rounder(t, i, x) for i, x in enumerate(x + y for x, y in zip(apply(A, h), drive[t]))]
        return h

    def logits(h):
        return [x + y for x, y in zip(apply(W, h), u)]

    z_ref = logits(run(lambda t, i, x: nearest_even(x, steps[t])))
    need([str(x) for x in z_ref] == report["reference_logits"], "reference logits differ")
    top = max(z_ref)
    need(z_ref.count(top) == 1 and report["target"] == z_ref.index(top), "target is not the strict reference argmax")
    j = report["target"]
    h_nom = run(lambda t, i, x: x)

    rows = report["competitors"]
    need(sorted(r["k"] for r in rows) == [k for k in range(V) if k != j], "competitor set is not every k != target")
    refuting, open_ = [], []
    for r in rows:
        k = r["k"]
        w = [a - b for a, b in zip(W[j], W[k])]
        m_hat = sum((a * b for a, b in zip(w, h_nom)), F(0)) + u[j] - u[k]
        g, width = list(w), F(0)
        for t in reversed(range(T)):
            width += steps[t] * sum(abs(x) for x in g)
            g = [sum((g[a] * A[a][b] for a in range(d)), F(0)) for b in range(d)]
        need(r["nominal_margin"] == str(m_hat), f"nominal margin for {k} differs")
        need(r["width"] == str(width), f"width for {k} differs")
        need(r["lower"] == str(m_hat - width), f"lower bound for {k} differs")
        if m_hat - width > 0:
            need("witness" not in r and "realized" not in r, f"competitor {k} is closed but carries a witness")
            continue
        need("witness" in r and "realized" in r, f"open competitor {k} has no replayed witness")
        wit = r["witness"]
        need(len(wit) == T and all(len(row) == d for row in wit), f"witness for {k} has the wrong shape")
        zw = logits(run(lambda t, i, x: round_choice(x, steps[t], wit[t][i])))
        realized = zw[j] - zw[k]
        need(r["realized"] == str(realized), f"realized margin for {k} differs")
        need(m_hat - width <= realized, f"enclosure for {k} is inverted")
        (refuting if realized <= 0 else open_).append(k)

    if refuting:
        expected = ("refuse", refuting[0], open_)
    elif open_:
        expected = ("unresolved", None, open_)
    else:
        expected = ("accept", None, [])
    got = (report["decision"], report["refuting_competitor"], report["open_competitors"])
    need(got == expected, f"decision {got} does not follow from the replay; expected {expected}")
    return report["decision"]


def main():
    if len(sys.argv) != 3:
        raise SystemExit("usage: check_context_certificate.py REPORT.json INSTANCE.json")
    report, raw = (json.load(open(p)) for p in sys.argv[1:])
    try:
        decision = check(report, raw)
    except Rejected as e:
        raise SystemExit(f"REJECT: {e}")
    print(f"PASS: {raw.get('name')} {decision}")


if __name__ == "__main__":
    main()
