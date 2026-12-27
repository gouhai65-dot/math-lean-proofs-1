"""Enumerate the finite representatives for moving arcs, up to six tests.

At each sampled point this checks the original inequalities. The search
is independent of the tree algorithm and the binomial expression.
"""
from itertools import permutations
from math import factorial, prod

EXPECTED = {2: (4, 4), 3: (6, 8, 8), 4: (8, 16, 16, 16),
            5: (10, 24, 32, 32, 32), 6: (12, 34, 58, 64, 64, 64)}


def solve(n):
    if not 2 <= n <= 6:
        raise ValueError("use two through six tests")
    size = 1 << n
    mask = (1 << size) - 1
    all_points = (1 << (size * (n+1))) - 1

    def arc(period, start):
        # Bit i + t*size is the point i+t/n in the closed cell i.
        # Store both occurrences of a shared endpoint.
        width = (period//2 + 1)*n - 1
        return sum(1 << (i + t*size)
                   for i in range(size) for t in range(n+1)
                   if (i*n + t - start) % (period*n) <= width)

    periods = [size >> i for i in range(n-1)]
    options = {(i, rank): [arc(period, k*n + rank)
                           for k in range(period if i else 1)]
               for i, period in enumerate(periods) for rank in range(1, n)}
    best = [0]*n
    seen = 0
    shift = [size << t for t in range(n.bit_length())]

    def visit(i, accepted):
        nonlocal seen
        if i == n-1:
            # The final interval passes at every grid point.
            seen += 1
            for budget, points in enumerate(accepted):
                for count in shift:
                    points |= points >> count
                total = (points & mask).bit_count()
                if total > best[budget]:
                    best[budget] = total
            return
        for passed in options[i, order[i]]:
            # To stay within r, pass now with at most r earlier failures,
            # or arrive with at most r-1 earlier failures.
            child = [accepted[0] & passed]
            child.extend((accepted[k] & passed) | accepted[k-1] for k in range(1, i+1))
            child.append(all_points)
            visit(i+1, child)

    for order in permutations(range(1, n)):
        visit(0, [all_points])
    if seen != factorial(n-1)*prod(periods[1:]):
        raise ValueError("wrong enumeration size")
    return seen, tuple(best)


if __name__ == "__main__":
    for length, expected in EXPECTED.items():
        count, values = solve(length)
        if values != expected:
            raise ValueError((length, values))
        print(length, count, values)
