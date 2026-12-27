"""Independently bound the two lattice kernels before any norm simplification."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import json

PREC = 10**40
LIMITS = (17, -28, 45, -72, 126, -162, 547, -215, -39, 146, 76, 51, 30, 19)
PAIRS = ((3, 1), (5, 2), (8, 3), (13, 5), (21, 8))


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def root_lower(x):
    x = Q(x)
    return Q(isqrt((x.numerator * PREC**2)//x.denominator), PREC)


W0 = root_lower(5)
W1 = W0 + Q(1, PREC)
P0, P1 = (W0+1)/2, (W1+1)/2
B0, B1 = P0-1, P1-1


def linear(a, b, lo=B0, hi=B1):
    return min(a+b*lo, a+b*hi), max(a+b*lo, a+b*hi)


def invsquare(l, h):
    require(l*h > 0, "unresolved pole")
    return 1/max(l*l, h*h), 1/min(l*l, h*h)


def raw(m, b):
    """u^-3 times the difference of the inverse squares with scales W+1 and W."""
    l, h = linear(m, b)
    require(l > 0, "not a positive abscissa")
    old = invsquare(l/W1-b, h/W0-b)
    new = invsquare(l/(W1+1)-b, h/(W0+1)-b)
    ends = [d/u**3 for d in (new[0]-old[1], new[1]-old[0]) for u in (l, h)]
    return min(ends), max(ends)


def power_pair(k):
    m, b = 1, 0
    for _ in range(abs(k)):
        if k > 0:
            m, b = m+b, m
        else:
            m, b = b, m-b
    return m, b


def norm(m, b):
    l, h = linear(m, b)
    ll, hh = linear(m, -b, P0, P1)
    prod = [x*y for x in (l, h) for y in (ll, hh)]
    n = round(min(prod))
    require(max(abs(n-z) for z in prod) < Q(1,10**20), "norm isolation")
    return n


def consistent(pair, true_bounds):
    # Diagnostic only. The rigorous bounds are proved independently by raw().
    l, h = linear(*map(Q, pair), P0, P1)
    a, b = true_bounds
    return l <= b and a <= h and max(h, b)-min(l, a) < Q(1,10**22)


def check(data):
    require(W0**2 < 5 < W1**2, "bad enclosure")
    require(data["basis"] == ["1", "phi"] and len(data["terms"]) == 14, "header")
    seen = set()
    for i, row in enumerate(data["terms"]):
        if i < 9:
            k = i-6
            require(row["unit_power"] == k, "missing unit")
            m, b = power_pair(k)
            require(abs(norm(m, b)) == 1, "not a unit")
        else:
            m, b = PAIRS[i-9]
            require(row["mb"] == [m,b] and row["norm"] == norm(m,b)
                    and abs(norm(m,b)) > 1, "wrong nonunit")
        require((m,b) not in seen, "duplicate contribution")
        seen.add((m,b))
        low, high = raw(m,b)
        require(Q(row["gt"]) == Q(LIMITS[i],100) < low, "variation cutoff")
        require(consistent(row["variation"], (low,high)), "field coordinate mismatch")
    # Find representatives by the half-open interval [1,phi), including the
    # exact boundary points u=1 and u=phi via their integer coordinates.
    small = []
    for b in range(-3,4):
        for m in range(-5,6):
            l, h = linear(m,b)
            if (m,b) == (1,1):
                continue
            if h < 1 or l > P1:
                continue
            require(1 <= l and h < P0, "representative test")
            small.append([m,b,norm(m,b)])
    require(data["small_orbits"] == small, "short representatives")
    require(25*B1*P1**6 < 17**2, "geometric factor")
    weight = sum(1/(n*n*root_lower(abs(n))) for _,_,n in small if abs(n)>1)
    # Sum 4,...,31 one by one, then use a decreasing integral from 31.
    for sign in (-1,1):
        for b in range(4,32):
            z = b*W0+sign
            weight += 1/(z*z*root_lower(z))
        weight += 2/(3*W0*z*root_lower(z))
    require(weight <= Q(data["upper_nonunit_weight"]) < Q(86,1000), "orbit bound")
    tail = tuple(5*(r**3+r**8)/(1-r) for r in (B0,B1))
    require(consistent(data["upper_unit_tail"], tail) and tail[1] < Q(338,100),
            "unit remainders")
    result = Q(sum(LIMITS),100) - Q(338,100) - 17*Q(86,1000)
    require(Q(data["lower_pi_squared_times_limit"]) == result > Q(1,2), "final bound")
    return result


if __name__ == "__main__":
    import sys
    path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/"certificates"/"flint.json"
    print("14 lattice comparisons, normalized limit >", check(json.loads(path.read_text(encoding="utf8"))))
