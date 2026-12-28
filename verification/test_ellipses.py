"""Independent checks of ellipse measurements and the integral four-shape identity."""
from fractions import Fraction as Q
from math import fsum, isqrt, pi, sin, sqrt
import unittest


def axes(p, q):
    if not p > q > 0:
        raise ValueError("Require p > q > 0")
    g = p*p + q*q
    return [(p*p, q*q), (g, 2*p*q), (g, p*p - q*q), ((p+q)**2, (p-q)**2)]


def coefficients(p, q):
    m = (p*p + q*q)**2
    return m + 4*p*p*q*q, -m, p**4 + q**4, -m, 16*p*p*q*q*(p*p-q*q)**2


def rational_root(t):
    r = Q(isqrt(t.numerator), isqrt(t.denominator))
    return r if r*r == t else None


def reflected(t):
    return (1-t)/(1+t)


def rational_shapes(t):
    """Take the rational forward and inverse Landen steps and reflect the pair."""
    group = {t}
    forward, inverse = rational_root(t), rational_root(1-t*t)
    if forward:
        group.add(2*forward/(1+t))
    if inverse:
        group.add(reflected(inverse))
    return group | {reflected(x) for x in group}


def perimeter_over_pi(a, b):
    """Enclose (a+b) times the sum of binom(1/2,j)^2 h^j, h=((a-b)/(a+b))^2.

    In the speed integral expand |1 + sqrt(h) exp(2it)| in the two
    conjugate factors. Only products of equal powers survive averaging.
    Round each term outwards and bound the remaining ratios by h.
    """
    h = Q(a-b, a+b)**2
    scale = 10**42
    low = high = left = right = scale
    j = 0
    while high > 10**5:
        j += 1
        n = h.numerator * (2*j-3)**2
        d = h.denominator * (2*j)**2
        low, high = low*n//d, (high*n+d-1)//d
        left += low
        right += high
    factor = Q(a+b, scale)
    return left*factor, (right + high*h/(1-h))*factor


def atan_inverse(n):
    # Even partial sum and the next odd partial sum.
    s = sum(Q((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(32))
    return s, s + Q(1, 65*n**65)


def residual(p, q, coeff):
    """Enclose H(A/pi, B/pi, C/pi, D/pi) minus the last coefficient divided by pi."""
    lo5, hi5 = atan_inverse(5)
    lo239, hi239 = atan_inverse(239)
    lo, hi = 16*lo5 - 4*hi239, 16*hi5 - 4*lo239
    boxes = [perimeter_over_pi(a, b) for a, b in axes(p, q)]
    terms = []
    for k, (i, j) in zip(coeff[:4], [(0, 2), (1, 2), (1, 3), (0, 3)]):
        terms.append([k*x*y for x, y in zip(boxes[i], boxes[j])])
    terms.append([-coeff[4]/hi, -coeff[4]/lo])
    return sum(map(min, terms)), sum(map(max, terms))


def integrals(k, n=512):
    """Midpoint quadrature for K(k), E(k), with modulus k."""
    dt = pi/(2*n)
    values = [sqrt(1-(k*sin((i+0.5)*dt))**2) for i in range(n)]
    return dt*fsum(1/d for d in values), dt*fsum(values)


class EllipseTests(unittest.TestCase):
    def test_circle(self):
        for r in (1, 3, 17):
            self.assertEqual(perimeter_over_pi(r, r), (2*r, 2*r))
        self.assertEqual(integrals(0), (pi/2, pi/2))
        for p, q in ((2, 2), (2, 0), (2, 3), (1, -1)):
            with self.assertRaises(ValueError):
                axes(p, q)

    def test_shapes(self):
        self.assertEqual(rational_shapes(Q(2, 3)), {Q(2, 3), Q(1, 5)})
        for p in range(2, 19):
            for q in range(1, p):
                t, u, v, w = (Q(b, a) for a, b in axes(p, q))
                shapes = {t, u, v, w}
                self.assertEqual(len(shapes), 4)
                self.assertEqual((reflected(t), reflected(u)), (v, w))
                self.assertEqual(u*u + v*v, 1)
                for s in shapes:
                    self.assertEqual(rational_shapes(s), shapes)

    def test_landen(self):
        for k in (1/9, 1/5, 3/5, 4/5):
            K, E = integrals(k)
            K1, E1 = integrals(2*sqrt(k)/(1+k))
            self.assertAlmostEqual(K1, (1+k)*K, places=13)
            self.assertAlmostEqual((1+k)*E1, 2*E-(1-k*k)*K, places=13)
        a, b, c = (integrals(k)[1] for k in (1/9, 3/5, sqrt(15)/4))
        self.assertAlmostEqual(18*a-35*b+20*c, 0, places=12)
        self.assertGreater(abs(18*a-35*b-20*c), 1)

    def test_rows(self):
        for u in (1/2, 2/5, 3/7, 3/4):
            t, q = u*u, 2*u/(1+u*u)
            s = 2*sqrt(q)/(1+q)
            a, b, c = (integrals(sqrt(1-r*r))[1] for r in (t, q, s))
            self.assertAlmostEqual(2*a/(1+t)-(2+q)*b+q*(1+q)*c, 0, places=13)
        # A degree-three example uses squared axis ratios 5/32 and 125/128.
        K, E = integrals(sqrt(1-5/32))
        K1, E1 = integrals(sqrt(1-125/128))
        self.assertAlmostEqual(3*K1, 2*K, places=13)
        self.assertAlmostEqual(2*E1, E+5*K/6, places=13)

    def test_elimination(self):
        # Both sides are bilinear in (A,B) and (C,D) and homogeneous of
        # degree four in p,q. Four basis pairs and five values of p at q=1
        # determine all coefficients. The right side expands the Legendre
        # determinant after substituting the two Landen differences.
        for p in range(2, 7):
            ac, bc, bd, ad, _ = coefficients(p, 1)
            for A, B in ((1, 0), (0, 1)):
                for C, D in ((1, 0), (0, 1)):
                    lhs = ac*A*C + bc*B*C + bd*B*D + ad*A*D
                    x, y = B-A, 2*C-D
                    rhs = (p*p-1)**2*x*C + 2*p*p*y*B - (p*p+1)**2*x*y
                    self.assertEqual(lhs, rhs)

    def test_integral_quartets(self):
        self.assertEqual(coefficients(2, 1), (41, -25, 17, -25, 576))
        for p, q in ((2, 1), (3, 1), (4, 1), (5, 2), (7, 3), (6, 2)):
            with self.subTest(p=p, q=q):
                lo, hi = residual(p, q, coefficients(p, q))
                self.assertLessEqual(lo, 0)
                self.assertGreaterEqual(hi, 0)
                self.assertLess(hi-lo, Q(1, 10**25))

    def test_wrong_signs(self):
        for i in range(5):
            values = list(coefficients(5, 2))
            values[i] *= -1
            lo, hi = residual(5, 2, values)
            self.assertFalse(lo <= 0 <= hi)


if __name__ == "__main__":
    unittest.main()
