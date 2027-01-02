"""Check real endpoint witnesses, price bounds and independent binomial values.

The only inputs are checked integers. No generator or third-party import is used.
"""
from __future__ import annotations

from bisect import bisect_right
from itertools import accumulate
import json
from math import comb
from pathlib import Path

CERT = Path(__file__).resolve().parents[1] / "certificates" / "arcs.json"


def require(condition, *context):
    if not condition:
        raise ValueError(context)


def nat(x):
    return type(x) is int and x >= 0


def bound(n, r, prices):
    """Any list of nonnegative integers of the right length gives an upper bound."""
    require(type(prices) is list and len(prices) == n-1 and all(map(nat, prices)), "price")
    row = [int(k <= r) for k in range(n+1)]
    for c in prices:
        row = [max(x + y, 2*x - c) for x, y in zip(row, row[1:])]
        require(all(x >= y for x, y in zip(row, row[1:])), "increasing payoff")
    return 2 * (row[0] + sum(prices))


def vertices(starts, extra=0):
    """Range additions on the integer vertices strictly outside each closed lift."""
    size = 1 << len(starts)
    increments = [0] * (size + 1)
    for i, start in enumerate(starts):
        period = size >> i
        require(nat(start) and start < period, "position", i)
        width = period // 2 + (extra if i == 0 else 0)
        for a in range(start - period, size, period):
            # Failure means a + width < x < a + period.
            lo, hi = max(a + width + 1, 0), min(a + period, size)
            if lo < hi:
                increments[lo] += 1
                increments[hi] -= 1
    return list(accumulate(increments))[:-1]


def cell_costs(starts, extra=0):
    values = vertices(starts, extra)
    return [min(values[i], values[(i+1) % len(values)]) for i in range(len(values))]


def witness(n, r, record):
    require(type(record) is dict and set(record) ==
            {"steps", "misses", "maximum", "prices", "starts"}, "record keys")
    require(nat(record["steps"]) and nat(record["misses"]) and
            (record["steps"], record["misses"]) == (n, r), "parameters", n, r)
    best, starts = record["maximum"], record["starts"]
    require(nat(best) and type(starts) is list and len(starts) == n, "shape")
    cap = bound(n, r, record["prices"])
    hits = sum(c <= r for c in cell_costs(starts))
    require(best == cap == hits, "lower and upper bounds", n, r, best, cap, hits)
    wider = sum(c <= r for c in cell_costs(starts, 1))
    require(wider == min(1 << n, best+1), "extra cell", n, r)
    return best


def changes(depth):
    """Reverse polynomial recurrence, retaining a triangle of coefficients."""
    row = [1] + [0] * (depth-1)
    indices = [1]
    while row:
        width = row[0]
        indices.append(indices[-1] + width)
        row = [sum(comb(width, z+1-i) * row[i] for i in range(z+2))
               + comb(width, z+1) - comb(width, z+2) for z in range(len(row)-1)]
    return indices


def formula(n, r, indices):
    """m[j] = j minus the number of stage starts at or before j."""
    require(n < indices[-1], "short stage table")
    value = sum(comb(n-1, k) for k in range(min(n, r+1)))
    for j in range(1, n):
        top = j - bisect_right(indices, j)
        p = n-1-j
        value += comb(p, max(r-top, min(r, p//2)))
    result = 2*value
    require((result == 1 << n) == (r >= n - bisect_right(indices, n)), "threshold")
    return result


def verify(data):
    require(type(data) is dict and set(data) == {"format", "small", "large"}
            and nat(data["format"]) and data["format"] == 1, "format")
    indices = changes(7)
    require(indices == [1, 2, 4, 9, 32, 396, 73071, 2659344814], "stage lengths")
    small = [(n, r) for n in range(1, 19) for r in range(n)]
    require(type(data["small"]) is list and len(data["small"]) == len(small), "size")
    for (n, r), record in zip(small, data["small"]):
        best = witness(n, r, record)
        require(best == formula(n, r, indices), "formula mismatch", n, r)
    large = [(n, r) for n in (24, 31, 32, 64, 83, 100, 127, 256, 512)
             for r in sorted({0, 1, 2, n//3, n//2, 2*n//3, n-3, n-2, n-1, n, n+2})]
    require(type(data["large"]) is list and len(data["large"]) == len(large), "large size")
    for (n, r), row in zip(large, data["large"]):
        require(type(row) is list and all(map(nat, row))
                and row == [n, r, formula(n, r, indices)], "large value", n, r)
    print("Verified", len(small), "pairs of bounds and widenings,", len(large), "large values")


def main():
    verify(json.loads(CERT.read_bytes()))


if __name__ == "__main__":
    main()
