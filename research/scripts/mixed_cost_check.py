"""Exhaustive check of the mixed-cost conjecture for unit fractions.

Conjecture: the fewest halving/division steps that reach 1/q exactly is
    chainCost(q) = floor(log2 q) + popcount(q) - 1.

Works backwards from 1/q. A mark x = a/b is kept canonical (a <= b/2, since reading
from the other end is free). Its two parents are 2x (undo a halving) and x/(1-x)
(undo a division); both have denominator <= b, so the search is finite.

Usage: python3 mixed_cost_check.py LO HI
"""
import math
import sys
from collections import deque


def chain_cost(n: int) -> int:
    return 0 if n <= 1 else n.bit_length() - 1 + bin(n).count("1") - 1


def canon(a: int, b: int) -> tuple[int, int]:
    g = math.gcd(a, b)
    a, b = a // g, b // g
    return (min(a, b - a), b)


def cost(a: int, b: int) -> int:
    start = canon(a, b)
    if start[0] == 0:
        return 0
    dist = {start: 0}
    queue = deque([start])
    while queue:
        x = queue.popleft()
        a, b = x
        for p in (canon(2 * a, b), canon(a, b - a)):
            if p[0] == 0:
                return dist[x] + 1
            if p not in dist:
                dist[p] = dist[x] + 1
                queue.append(p)
    raise ValueError("unreachable")


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    bad = [(q, cost(1, q), chain_cost(q)) for q in range(lo, hi + 1) if cost(1, q) != chain_cost(q)]
    print(f"q in [{lo}, {hi}]: {len(bad)} counterexamples {bad[:10]}")
