"""Independent exact checks for the cylinder report. Python 3, standard library.

A finite graph keeps *all* path lengths. Its proof obligation is the integer
layer inequality. The local and rational tests below are separate diagnostics.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product


def check(ok):
    if not ok:
        raise AssertionError("certificate failed")


def legal(k, x, nbr):
    return x >= k or x + sum(max(a - 1, 0) for a in nbr) >= k


def all_lengths(M):
    # State (w_{i-1}, w_i, w_1 + e_1 + ... + e_{i-1}).
    # M bounds each physical layer, and all summands in the budget are >= 0.
    start = [(0, b, b) for b in range(min(5, M) + 1)]
    pending = list(start)
    arcs, rev = defaultdict(list), defaultdict(list)
    seen, final = set(), set()
    while pending:
        state = a, b, cost = pending.pop()
        if state in seen:
            continue
        seen.add(state)
        for c in range(M + 1):
            e = a + 3 * b + c - M
            if e < 0 or cost + e > 5:
                continue
            # If c=0 it may represent either the boundary OR a genuine layer.
            if c == 0 and cost + e + b <= 5:
                final.add(state)
            nxt = b, c, cost + e
            arcs[state].append(nxt)
            rev[nxt].append(state)
            pending.append(nxt)
    useful = set(final)
    pending = list(final)
    while pending:
        for state in rev[pending.pop()]:
            if state not in useful:
                useful.add(state)
                pending.append(state)

    def paths(state, prefix, ancestors):
        if state not in useful:
            return
        check(state not in ancestors)  # no productive cycle may be dropped
        here = prefix + (state[1],)
        if state in final:
            yield here
        for nxt in arcs[state]:
            yield from paths(nxt, here, ancestors | {state})

    return len(seen), len(useful), sorted(
        w for state in start for w in paths(state, (), set()))


def cost(k, grid):
    m = len(grid[0])
    for i, row in enumerate(grid):
        check(m >= 3 and len(row) == m)
        for j, x in enumerate(row):
            nbr = [row[j-1], row[(j+1) % m]]
            nbr.extend(grid[r][j] for r in (i-1, i+1) if 0 <= r < len(grid))
            check(0 <= x <= k+1 and legal(k, x, nbr))
    return sum(map(sum, grid))


def test_local():
    # If a neighbouring vertex has a deficit then our label is 0 and
    # that neighbour has label k. Charge the maximum possible count.
    count = 0
    for k in range(1, 11):
        for x, l, r, u, d in product(range(k + 2), repeat=5):
            nbr = l, r, u, d
            if not legal(k, x, nbr):
                continue
            count += 1
            net = x + sum(nbr) - k - 1
            if net < 0:
                check(x == k and sum(nbr) == 0)
            charge = (int(l == k) + int(r == k)) if x == 0 else 0
            check(2 * (net + int(net < 0)) >= charge)
    return count


def profile(n):
    # Write x_j = a_j x_1 + b_j and impose x_{n+1} = 0.
    a, b = [0, 1], [0, 0]
    for _ in range(n):
        a.append(-3*a[-1] - a[-2])
        b.append(1 - 3*b[-1] - b[-2])
    first = Fraction(-b[-1], a[-1])
    x = [p * first + q for p, q in zip(a, b)]
    check(x[0] == x[-1] == 0 and min(x[1:-1]) > 0)
    check(all(x[j-1] + 3*x[j] + x[j+1] == 1 for j in range(1, n+1)))
    return sum(x) - Fraction(n, 5)


if __name__ == "__main__":
    print("Legal local patterns checked:", test_local())
    for M, wanted in [(6, [(2,)]), (8, [(2, 2)]), (9, []), (10, [])]:
        seen, useful, paths = all_lengths(M)
        check(paths == wanted)
        print("M, reachable, productive, accepted weights:", M, seen, useful, paths)
    check(cost(1, [[2, 0, 0]]) == 2)
    check(cost(1, [[2, 0, 0, 0], [0, 0, 2, 0]]) == 4)
    for t in [0, 1, 5, 98, 10**30]:
        k = 11*t+1
        for m in [3, 4, 11]:
            grid = [[a*t+1]*m for a in (3, 2, 2, 3)]
            check(cost(k, grid) == (10*t+4)*m)
    values = [(profile(n), n) for n in range(1, 257)]
    check(min(values) == (Fraction(1, 10), 2))
    check(min(values[2:]) == (Fraction(6, 55), 4))
    print("Profile minima for 1..256 and 3..256:", min(values), min(values[2:]))
