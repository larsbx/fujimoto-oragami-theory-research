"""Exhaustive check of the mixed-cost conjecture for unit fractions.

Conjecture: the fewest halving/division steps that reach 1/q exactly is
    chainCost(q) = floor(log2 q) + popcount(q) - 1.

Works backwards from 1/q. A mark x = a/b is kept canonical (a <= b/2, since reading
from the other end is free). Its two parents are 2x (undo a halving) and x/(1-x)
(undo a division); both have denominator <= b, so the search is finite.

Usage:
    python3 mixed_cost_check.py LO HI            # check 1/q for q in [LO, HI]
    python3 mixed_cost_check.py LO HI --worst    # worst numerator p/q against 2*floor(log2 q)
"""
import math
import sys
from collections import deque
from fractions import Fraction

PAID_OPS = ("half", "near", "far")

def apply_operation(op: str, x: Fraction) -> Fraction:
    """Literal chronological source operation on [0,1]."""
    if not 0 <= x <= 1:
        raise ValueError("illegal mark")
    if op == "half": return x / 2
    if op == "near": return x / (1 + x)
    if op == "far": return 1 / (1 + x)
    if op == "flip": return 1 - x
    raise ValueError("unknown operation")

def operation_cost(op: str, d: int = 1, h: int = 1) -> int:
    if op == "flip": return 0
    if op == "half": return h
    if op in ("near", "far"): return d
    raise ValueError("unknown operation")


def chain_cost(n: int) -> int:
    return 0 if n <= 1 else n.bit_length() - 1 + bin(n).count("1") - 1


def canon(a: int, b: int) -> tuple[int, int]:
    g = math.gcd(a, b)
    a, b = a // g, b // g
    return (min(a, b - a), b)


def inverse_parents(a: int, b: int):
    return canon(2 * a, b), canon(a, b - a)


def cost(a: int, b: int) -> int:
    start = canon(a, b)
    if start[0] == 0:
        return 0
    dist = {start: 0}
    queue = deque([start])
    while queue:
        x = queue.popleft()
        a, b = x
        for p in inverse_parents(a, b):
            if p[0] == 0:
                return dist[x] + 1
            if p not in dist:
                dist[p] = dist[x] + 1
                queue.append(p)
    raise ValueError("unreachable")


def minimum_program(a: int, b: int) -> tuple[str, ...]:
    """Lift the original canonical inverse BFS to an ideal shortest paid witness."""
    if b <= 0 or not 0 <= a <= b:
        raise ValueError("illegal target")
    target = Fraction(a, b)
    root, start = (0, 1), canon(a, b)
    queue = deque([start])
    child = {start: None}
    while root not in child:
        x = queue.popleft()
        for p in inverse_parents(*x):
            if p not in child:
                child[p] = x
                queue.append(p)
    x, p, result = Fraction(1), root, ()
    while child[p] is not None:
        nxt = child[p]
        wanted = Fraction(*nxt)
        options = []
        for pre in ((), ("flip",)):
            y = 1 - x if pre else x
            for op in PAID_OPS:
                z = apply_operation(op, y)
                for post in ((), ("flip",)):
                    if (1 - z if post else z) == wanted:
                        options.append(pre + (op,) + post)
        result += min(options, key=lambda w: (len(w), w))
        x, p = wanted, nxt
    if x != target:
        assert 1 - x == target
        result += ("flip",)
    return result


def worst(q: int) -> tuple[int, int]:
    """Largest exact cost over reduced p/q, with a numerator attaining it."""
    return max((cost(p, q), p) for p in range(1, q // 2 + 1) if math.gcd(p, q) == 1)


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    if "--worst" in sys.argv:
        over = [(q, *worst(q)) for q in range(max(lo, 3), hi + 1)
                if worst(q)[0] > 2 * (q.bit_length() - 1)]
        print(f"q in [{lo}, {hi}]: {len(over)} q with worst cost > 2*floor(log2 q) {over[:10]}")
    else:
        bad = [(q, cost(1, q), chain_cost(q)) for q in range(lo, hi + 1)
               if cost(1, q) != chain_cost(q)]
        print(f"q in [{lo}, {hi}]: {len(bad)} counterexamples {bad[:10]}")
