"""Exact diagnostics for Algebraic ratios of positive Bessel zeros.

Run with Python 3.11+ and the standard library. These finite calculations
check algebraic identities and rational bounds, not asymptotic error terms.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, lcm


def check(ok):
    if not ok:
        raise AssertionError("phase diagnostic failed")


def phase_coefficients(nu):
    # h_j from DLMF 10.17.1, log(sum h_j z^j) by formal differentiation.
    h, g = [Q(1)], [Q(0)]
    for j in range(1, 6):
        h.append(h[-1] * (4*nu**2 - (2*j-1)**2) / (8*j))
        g.append(h[j] - sum((k*g[k]*h[j-k] for k in range(1, j)), Q(0))/j)
    # Evaluate the odd part at z=i/x and divide by i.
    a, b, e = g[1], -g[3], g[5]
    u = nu**2-Q(1, 4)
    check(a == u/2 and b == u*(u-6)/24)
    check(e == a*(a*a-14*a+15)/10)
    check(a*e-2*b*b == a*a*(2*a*a-48*a+45)/45)
    return a, b, e


def expansion_checks():
    orders = sorted({Q(m, n) for n in range(1, 16) for m in range(-30, 31)})
    for nu in orders:
        a, b, e = phase_coefficients(nu)
        if abs(nu) == Q(1, 2):
            check(a == b == e == 0)
        else:
            check(a*e != 2*b*b)
    return len(orders)


def model_checks():
    # lambda cancels exactly from the three determinants.
    count = 0
    for slope, c in [(Q(1), Q(-3, 8)), (Q(7, 3), Q(19, 5))]:
        def det(x, y):
            return x*(slope*y+c/y)-y*(slope*x+c/x)
        for a, b, d in combinations([Q(i, 12) for i in range(1, 25)], 3):
            u, v, w = det(a, b), det(b, d), det(a, d)
            U = (w*w-u*u-v*v)**2 - 4*u*u*v*v
            V = (u*v*w)**2
            check(V != 0 and c*c*U == V)
            D = lcm(12, *((slope*x+c/x).denominator for x in (a, b, d)))
            check((D**12*U).denominator == (D**12*V).denominator == 1)
            count += 1
    return count


def grid_checks():
    for d in range(3, 1003):
        b = Q(1, 4)-Q(1, 2*d)
        c = Q(1, 2)-b
        D = 4*d//gcd(d-2, 4)
        check((D*b).denominator == (D*c).denominator == 1)
        low, high = 2*b-4*b*b, 2*b+4*b*b
        check(low <= c and high <= 3*b and low+high == 4*b <= 1)
        for z, bound in [(Q(3, 2), Q(3, 4)), (Q(2), Q(2, 3))]:
            check(Q(1, 2)+1/(4*z)+high/(6*z*z) < bound)
    for q in range(1, 1001):
        r = Q(q+1, q)
        check(r+3/r <= 4 and 2*r*r+1 <= 9*r/2)
    return 1000


if __name__ == "__main__":
    print("Rational orders:", expansion_checks())
    print("Three determinant models:", model_checks())
    print("Shift denominators and consecutive ratios:", grid_checks())
