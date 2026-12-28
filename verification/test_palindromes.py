"""Finite checks of digit identities. Run with Python 3.11 or later."""
from fractions import Fraction as F
from functools import cache
from math import comb, factorial
import unittest


BASES = (2, 3, 4, 5, 7, 10, 16, 23, 37)


def digits(n, b):
    result = []
    while n:
        n, a = divmod(n, b)
        result.append(a)
    return result[::-1]


def count(x, b):
    a = digits(x, b)
    m = len(a) // 2
    candidate = a[:len(a)-m] + a[:m][::-1]
    return b**m + x // b**m - 2 + (candidate <= a)


def central_sums(b, parity, r, length):
    """Sum (2 N + 1 - b^n)^(2j) over all padded words, n=2h+parity."""
    c = [sum((2*a+1-b)**(2*j) for a in range(b)) for j in range(r+1)]
    row = c if parity else [1]+[0]*r
    for h in range(length):
        yield row
        w = 1 + b**(2*h+parity+1)
        row = [sum(comb(2*j, 2*k) * b**(2*k) * row[k] *
                   w**(2*(j-k)) * c[j-k] for k in range(j+1))
               for j in range(r+1)]


def isolate(values, b, r):
    """Apply shift factors to isolate the h^r b^((2r+1)h) term."""
    seq = list(values)
    root = b**(2*r+1)
    scale = factorial(r) * root**r
    for j in range(2*r+1):
        a = b**(2*j+1)
        for _ in range(min(j, 2*r-j) + (j != r)):
            seq = [y-a*x for x, y in zip(seq, seq[1:])]
            if j != r:
                scale *= root-a
    return [F(v, scale * root**h) for h, v in enumerate(seq)]


def special(b, m):
    """Evaluate the rational length generating function at t=1."""
    p = [sum(a**j for a in range(b)) for j in range(m+1)]

    @cache
    def padded(j, t):
        rest = sum(comb(j, h)*b**h*p[j-h] *
                   sum(comb(j-h, i)*b**i*padded(h, b**i*t)
                       for i in range(j-h+1)) for h in range(j))
        return ((j == 0)+t*p[j]+t*t*rest) * F(1, 1-b**(j+1)*t*t)

    return (1-b**m)*padded(m, 1)-2*(m == 0)


class PalindromeTests(unittest.TestCase):
    def test_prefix_boundaries(self):
        for b in BASES:
            seen = 0
            for x in range(1, 4097):
                a = digits(x, b)
                seen += a == a[::-1]
                self.assertEqual(count(x, b), seen, (b, x))
                d = b**(len(a)//2)
                self.assertTrue(d <= d*d+x-d*seen < 3*d)

    def test_resonant_moments(self):
        for b in BASES:
            for p in range(2):
                rows = list(central_sums(b, p, 6, 51))
                for r in range(1, 7):
                    leading = (F(factorial(2*r), factorial(r)) *
                               F(b*b-1, 3*b)**r * b**(p*(r+1)))
                    out = isolate((v[r] for v in rows), b, r)
                    self.assertEqual(out, [leading]*(52-(r+1)**2), (b, p, r))

    def test_first_special_values(self):
        for b in BASES:
            self.assertEqual(special(b, 0), -2)
            self.assertEqual(special(b, 1), -F(b*(b*b+b+2), 2*(b*b+b+1)))

    def test_sharpness_tables(self):
        for b in range(2, 10):
            for q in range(1, b):
                v = [(-1)**a*comb(q, a) for a in range(b)]
                d = 2*b*max(map(abs, v))**2
                table = [[d//b + x*y for y in v] for x in v]
                for row in table + list(zip(*table)):
                    self.assertTrue(min(row) > 0 and sum(row) == d)
                for i in range(2*q+1):
                    for j in range(2*q-i+1):
                        shift = sum((table[a][y]-d//b)*a**i*y**j
                                    for a in range(b) for y in range(b))
                        expected = factorial(q)**2 if i == j == q else 0
                        self.assertEqual(shift, expected, (b, q, i, j))

    def test_delayed_resonance(self):
        # Extract log M by (d/du log M) M = dM/du in divided powers.
        perm = (1, 2, 7, 6, 4, 8, 5, 0, 3)
        self.assertEqual(sorted(perm), list(range(9)))
        moments = {(i,j): F(sum(a**i*y**j for a,y in enumerate(perm)), 9)
                   for i in range(5) for j in range(5)}
        cumul = {}
        for i in range(1, 5):
            for j in range(5):
                cumul[i,j] = moments[i,j] - sum(
                    comb(i-1,p-1)*comb(j,q)*cumul[p,q]*moments[i-p,j-q]
                    for p in range(1, i+1) for q in range(j+1) if (p,q) != (i,j))
        self.assertEqual([cumul[i,i] for i in range(1, 5)], [0, 0, 0, F(282160, 9)])


if __name__ == "__main__":
    unittest.main()
