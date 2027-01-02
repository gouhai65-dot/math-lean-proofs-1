"""Generate closed semicircles, dual prices and benchmark values with integers."""
from __future__ import annotations

import argparse
import json
from pathlib import Path

CERT = Path(__file__).resolve().parents[1] / "certificates" / "arcs.json"


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def schedule(n, r):
    """Run the vector algorithm with n tests and a budget r."""
    require(n >= 1 and r >= 0, "invalid problem")
    counts = [1]
    chosen = []
    for step in range(2, n + 1):
        a = min(len(counts) - 1, max(0, r - (n - step) // 2))
        require(counts[a] > 0, "missing cost")
        chosen.append(a)
        new = counts + [0]
        for k, y in enumerate(counts):
            new[k + 1] += y
        new[a + 1] -= 1
        new[a] += 1
        if not new[-1]:
            new.pop()
        counts = new
    return 2 * sum(counts[:r + 1]), chosen


def prices(n, r, chosen):
    """Read the decisions backwards. Update differences of successive rewards."""
    diff = [int(k == r) for k in range(n + 2)]
    result = []
    for a in reversed(chosen):
        c = diff[a]
        result.append(c)
        diff = [2*x - min(x, c) + min(y, c) for x, y in zip(diff, diff[1:])] + [0]
    return result


def triple(points, cost):
    """Find two even centers and the intermediate point at this cost."""
    m = len(points)
    for c in range(0, m, 2):
        if points[c] == cost == points[c + 1] == points[(c + 2) % m]:
            return c
    raise ArithmeticError("missing triple")


def realize(n, r, best, choices):
    """Keep triples available for widening the very first test."""
    points = [0, 0]
    starts = [0]
    for step, a in enumerate(choices, 2):
        m = len(points)
        costs = points[::2]
        if step == n and best < 1 << n:
            require(a == r, "last decision")
            center = triple(points, r)
        else:
            top = max(costs)
            count = costs.count(top)
            # At most one level newly needs a triple.
            protect = None
            if top and count == 1:
                protect = top - 1
            elif count - int(a == top) >= 2:
                protect = top
            skip = set()
            if protect == a:
                c = triple(points, a)
                skip = {c, (c + 2) % m}
            center = next(i for i in range(0, m, 2)
                          if points[i] == a and i not in skip)
        starts.append(center)
        points = [points[i % m] + int((i - center) % (2*m) > m)
                  for i in range(2*m)]
    require(len(starts) == n, "length")
    return starts[::-1]


def sample(n, r):
    value, chosen = schedule(n, r)
    return dict(steps=n, misses=r, maximum=value,
                prices=prices(n, r, chosen), starts=realize(n, r, value, chosen))


def data():
    small = [sample(n, r) for n in range(1, 19) for r in range(n)]
    large = []
    for n in (24, 31, 32, 64, 83, 100, 127, 256, 512):
        for r in sorted({0, 1, 2, n//3, n//2, n*2//3, n-3, n-2, n-1, n, n+2}):
            large.append([n, r, schedule(n, r)[0]])
    return {"format": 1, "small": small, "large": large}


def encode(obj):
    return (json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n").encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--check", action="store_true")
    group.add_argument("--write", action="store_true")
    group.add_argument("--example", type=int, nargs=2, metavar=("STEPS", "MISSES"))
    args = parser.parse_args()
    if args.example:
        n, r = args.example
        if not (1 <= n <= 18 and r >= 0):
            parser.error("example requires 1 to 18 tests and a nonnegative budget")
        print(json.dumps(sample(n, r), indent=2))
        return
    payload = data()
    raw = encode(payload)
    if args.check:
        require(CERT.read_bytes() == raw, "different arc certificate")
    else:
        CERT.write_bytes(raw)
    print("Arc certificate:", len(payload["small"]), "witnesses and",
          len(payload["large"]), "large values")


if __name__ == "__main__":
    main()
