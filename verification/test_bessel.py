"""Exact checks for the Riccati and Bessel paper. Python standard library only.

The last test uses sign changes of the normalized hypergeometric series.
It locates a root in every indicated interval, without needing an ordinal
number or any assumption about asymptotic remainders.
"""
from fractions import Fraction as F
from itertools import combinations, product
import unittest


def column(d, initial, stop):
    """Coefficients in ordinary powers from u'' = -x^(d-2) u."""
    c = [F(0)] * (stop + 1)
    c[initial] = F(1)
    for j in range(d, stop + 1):
        c[j] = -c[j-d] / (j * (j-1))
    return c


def j_sign(d, numerator, denominator):
    """Sign of J_{-1/d}(numerator/denominator) by two rational partial sums."""
    if d < 2 or numerator <= 0 or denominator <= 0:
        raise ValueError("positive argument and d >= 2 required")
    # After the positive prefactor, term k divided by term k-1 is -a/b(k).
    a = numerator**2 * d

    def b(k):
        return 4 * denominator**2 * k * (d*k-1)

    k = 0
    total = term = 1
    # Both integers have the same implicit positive denominator prod_{1..k} b(j).
    while k < 640:
        k += 1
        old = total
        term *= -a
        total = old * b(k) + term
        # The next and all subsequent ratios are strictly less than one.
        if b(k+1) > a:
            if total > 0 and old > 0:
                return 1
            if total < 0 and old < 0:
                return -1
    raise ArithmeticError("insufficient series terms")


def mobius(m, t):
    a, b, c, d = m
    return (d*t-c) / (a-b*t)


def cr(p, q, r, v):
    return (v-p)*(q-r) / ((v-r)*(q-p))


def hankel(nu):
    """Recover the inverse-series coefficients from the first three amplitudes."""
    c = F(1)
    coeff = []
    for j in range(1, 4):
        c *= (4*nu**2 - (2*j-1)**2) / (8*j)
        coeff.append(c)
    a, u, v = coeff
    b = -v + a*u - a**3/3
    return -a, -a*a-b


class BesselTests(unittest.TestCase):
    def test_wronskian_and_rotation_support(self):
        for d in range(3, 20):
            n = 6*d
            a, b = (column(d, i, n+1) for i in (0, 1))
            self.assertEqual([i for i, x in enumerate(a) if x], list(range(0, n+2, d)))
            self.assertEqual([i for i, x in enumerate(b) if x], list(range(1, n+2, d)))
            for k in range(n+1):
                w = sum((k+1-2*j)*a[j]*b[k+1-j] for j in range(k+2) if a[j])
                self.assertEqual(w, int(k == 0))

    def test_projective_recovery(self):
        for b, c in product(map(F, (-3, -1, 1, 2)), repeat=2):
            m = (F(1), b, c, 1+b*c)
            points = [F(j, 7) for j in range(-5, 6)]
            y = [mobius(m, x) for x in points]
            self.assertEqual(len(set(y)), len(points))
            for i in range(3, len(points)):
                k = cr(*points[:3], points[i])
                u = y[1]-y[2]
                v = k*(y[1]-y[0])
                self.assertNotEqual(u, v)
                self.assertEqual(y[2] + u*(y[0]-y[2])/(u-v), y[i])

    def test_weight_cancellation(self):
        # Phase relation p*P1=q*P2. For first rows (a,b),(c,d), incidence
        # with the line (1,1) means a+b=c+d=0. Nonzero rows extend to SL2.
        for p, q in product(range(1, 6), repeat=2):
            def invariant(a, b, c, d):
                return (-b)**p * c**q - a**p * (-d)**q

            self.assertEqual(invariant(2, -2, 3, -3), 0)
            self.assertNotEqual(invariant(1, -2, 1, -3), 0)
            for t in (F(-3, 2), F(2), F(1, 11)):
                a, b, c, d = map(F, (3, 5, 2, -7))
                self.assertEqual(invariant(a*t**q, b/t**q, c*t**p, d/t**p),
                                 invariant(a, b, c, d))

    def test_three_determinants(self):
        for r, c in product((F(3, 2), F(5, 7)), (F(-2, 9), F(4, 3))):
            pts = [(x, r*x+c/x) for x in (F(n, 11) for n in range(1, 14))]
            for a, b, d in combinations(pts, 3):
                u, v, w = (x[0]*y[1]-x[1]*y[0] for x, y in ((a, b), (b, d), (a, d)))
                l = (w*w-u*u-v*v)**2-4*u*u*v*v
                self.assertNotEqual(u*v*w, 0)
                self.assertEqual(c*c*l, (u*v*w)**2)

    def test_quadratic_norm(self):
        # r satisfies h*r^2+k*r+l=0. Represent a+b*r by (a,b).
        for h, k, l in [(1, 0, -2), (1, -1, -1), (3, -4, -2)]:
            def mul(x, y):
                return (x[0]*y[0]-F(l, h)*x[1]*y[1],
                        x[0]*y[1]+x[1]*y[0]-F(k, h)*x[1]*y[1])

            for a, b in product(range(1, 14), range(1, 25)):
                norm = h*b*b + k*a*b + l*a*a
                self.assertNotEqual(norm, 0)
                self.assertEqual(mul((b, -a), (h*b+k*a, h*a)), (norm, 0))

    def test_phase_bounds(self):
        for d in range(3, 124):
            b = F(1, 4)-F(1, 2*d)
            c = F(1, 2)-b
            minus, plus = F(1, 4)-F(1, d)**2, (1-F(1, d))**2-F(1, 4)
            self.assertLessEqual(minus, c)
            self.assertLessEqual(plus, 3*b)
            self.assertEqual(plus+minus, 4*b)
            self.assertLess(F(2, 3)*plus+F(3, 4)*minus, 3*b)
        for q in range(1, 1001):
            r = F(q+1, q)
            self.assertLessEqual(r+3/r, 4)
            self.assertLessEqual(2*r*r+1, F(9, 2)*r)

    def test_resonant_coefficients(self):
        for d in range(4, 202, 2):
            e = d*d-2
            q = F(d*d, e)
            a, b = hankel(F(-1, d))
            c, f = hankel(F(-1, e))
            self.assertEqual(c, q*q*a)
            self.assertEqual(f-q**4*b, c*(q*q-1)/2)
            self.assertGreater(f/q**3-q*b, 0)
            if d == 4:
                self.assertEqual(q, F(8, 7))
                self.assertEqual(f/q**3-q*b, F(45, 3584))
                for j in range(1, 51):
                    self.assertEqual(q*(7*j+F(5, 8)), 8*j+F(5, 7))

    def test_positive_pole_brackets(self):
        # Open brackets (n/10^16, (n+1)/10^16), with j=1,2,4,8.
        rows = [
            (239585534952854878, 273812048987608049),
            (459478324185754444, 525118086074613493),
            (899291321301101513, 1027761510230921952),
            (1778932110024978048, 2033065268622274089),
        ]
        den = 10**16
        last = F(12, 1000)
        for a, b in rows:
            for d, n in ((4, a), (14, b)):
                self.assertEqual(j_sign(d, n, den)*j_sign(d, n+1, den), -1)
            x, xx = F(a, den), F(a+1, den)
            y, yy = F(b, den), F(b+1, den)
            lo, hi = x**3*(y-8*xx/7), xx**3*(yy-8*x/7)
            self.assertLess(last, lo)
            self.assertLess(lo, hi)
            self.assertLess(hi, F(45, 3584))
            last = hi


if __name__ == "__main__":
    unittest.main()
