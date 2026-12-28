"""Rational parameter tests and interval checks for Sections 1, 3 and 6."""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
import json
from math import gcd, isqrt
from rational_classes import directions


@dataclass(frozen=True)
class Box:
    lo: Q
    hi: Q

    def __add__(self, other):
        other = asbox(other)
        return Box(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        other = asbox(other)
        vals = [a * b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Box(min(vals), max(vals))

    __rmul__ = __mul__


def asbox(q):
    return q if isinstance(q, Box) else Box(Q(q), Q(q))


def atan_recip(n):
    # Alternating series, 80 terms (even number), positive first omitted term.
    a = sum(Q((-1) ** j, (2*j+1) * n**(2*j+1)) for j in range(80))
    return Box(a, a + Q(1, 161 * n**161))


PI = 16 * atan_recip(5) - 4 * atan_recip(239)


@lru_cache(None)
def ke(m):
    """Use m = k^2, never k. Integer-directed term recurrence and geometric tail."""
    assert 0 < m < 1
    scale = 10**72
    l = h = kl = kh = el = eh = scale
    j = 0
    while h > 10**6:
        j += 1
        a, b = m.numerator * (2*j - 1)**2, m.denominator * (2*j)**2
        l, h = l*a // b, (h*a+b-1) // b
        kl += l
        kh += h
        el -= (h + 2*j - 2) // (2*j - 1)
        eh -= l // (2*j - 1)
    tail = h*m/(1-m)
    factor = PI * Q(1, 2*scale)
    return (factor * Box(Q(kl), kh+tail), factor * Box(el-tail, Q(eh)))


def check_connection(r, m, n, d, z):
    """Recover cubic coefficients by the connection, not the torsion trace.

    Here m,n are squared axis ratios. The Gauss-Manin parameters are x,y.
    Logarithmically differentiate the product formulas for m,n twice.
    """
    def derivatives(f, exponents):
        terms = (-1/(2-r), 1/r, -1/(1-r), 1/(1+r))
        h = sum(e*t for e, t in zip(exponents, terms))
        dh = -sum(e*t*t for e, t in zip(exponents, terms))
        return f*h, f*(h*h + dh)
    dm, ddm = derivatives(m, (1, 3, -3, -1))
    dn, ddn = derivatives(n, (3, 1, -1, -3))
    x, y = 1-m, 1-n
    dy = dn/dm
    ddy = (dn*ddm-ddn*dm)/dm**3
    a = d/3
    assert a*a == dy*x*(1-x)/(3*y*(1-y))
    da = a/2*(ddy/dy + (1-2*x)/(x*(1-x)) - (1-2*y)*dy/(y*(1-y)))
    beta = 1/(3*a)
    delta = (1-y)*a + 2*y*(1-y)*da/dy - (1-x)*beta
    assert beta == 1/d and delta == 2*m/(3*z*d)


def exact_tests():
    cubic = square = grouping = 0
    for b in range(2, 49):
        for a in range(1, b):
            if gcd(a, b) != 1:
                continue
            u = Q(a, b)
            t = u*u
            q = 2*u/(1+t)
            v, w = (1-t)/(1+t), (1-q)/(1+q)
            assert q*q+v*v == 1 and len({t, q, v, w}) == 4
            assert w == ((1-u)/(1+u))**2
            assert isqrt(q.numerator)**2 != q.numerator or isqrt(q.denominator)**2 != q.denominator
            if b <= 16:
                assert directions(t*t) == ((t*t, q*q, 4*q/(1+q)**2), (w*w, v*v, 1-t*t))
                grouping += 1
            square += 1
            if u >= Q(1, 2):
                continue
            z = u*u/(1-u*u)
            m = u**3*(2-u)/((1-u)**3*(1+u))
            n = u*(2-u)**3/((1-u)*(1+u)**3)
            d = (1+u)/(1-u)
            assert 3*z**4 + 4*(1+m)*z**3 + 6*m*z**2 == m*m
            assert 0 < m < n < 1
            assert 2*m/z + 3*m + 2*m*(1-m)/(z+m) == d*d*n
            assert 2*m/z + 3 - 2*(1-m)/(z+1) == d*d
            check_connection(u, m, n, d, z)
            if b <= 16:
                assert directions(n) == ((m, n), (1-n, 1-m))
                grouping += 1
            cubic += 1
    return {"parameter_denominator_max": 48, "quartets": square, "degree_three": cubic,
            "grouping_denominator_max": 16, "grouping": grouping}


def enclosures():
    A, B, C, D = [4*a*ke(1-Q(b*b, a*a))[1] for a,b in [(4,1), (5,4), (5,3), (9,1)]]
    m, n = Q(5,32), Q(125,128)
    Kt, Et = ke(1-m)
    Ks, Es = ke(1-n)
    tests = {
        "quartet": 41*A*C-25*B*C+17*B*D-25*A*D-576*PI,
        "Landen": 18*ke(Q(1,81))[1]-35*ke(Q(9,25))[1]+20*ke(Q(15,16))[1],
        "cubic_K": 3*Ks-2*Kt,
        "cubic_E": 2*Es-Et-Q(5,6)*Kt,
        "cubic_theta": ke(n)[0]*Kt-3*ke(m)[0]*Ks,
    }
    result = {}
    for key, box in tests.items():
        assert box.lo <= 0 <= box.hi
        assert box.hi - box.lo < Q(1, 10**55)
        result[key] = "contains zero, width < 1e-55"
    return result


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    print(json.dumps({"exact": exact_tests(), "interval": enclosures()}, indent=2))
