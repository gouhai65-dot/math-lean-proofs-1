"""Exact quartet identities and independent finite checks of the modular formulas."""
from collections import Counter
from decimal import Decimal as D, localcontext
import unittest


PI = D("3.1415926535897932384626433832795028841971693993751058209749445923078164")


class Polynomial(Counter):
    """Integer polynomials keyed by sorted strings of one-letter variables."""
    def __add__(self, other):
        result = self.copy()
        result.update({"": other} if isinstance(other, int) else other)
        return result

    __radd__ = __add__

    def __mul__(self, other):
        if isinstance(other, int):
            other = {"": other}
        result = Polynomial()
        for s, a in self.items():
            for t, b in other.items():
                result["".join(sorted(s+t))] += a*b
        return result

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + (-1)*other

    def __rsub__(self, other):
        return (-1)*self + other


def recovery(m, values, index, pi):
    """Numerator and denominator for one missing perimeter in units of 4g."""
    a, b, c, d = values
    h = m*(1-m)*pi
    if index == 0:
        return h + 2*b*(2*c-(2-m)*d), 4*((1+m)*c-d)
    if index == 1:
        return h + 4*a*(d-(1+m)*c), 2*((2-m)*d-2*c)
    if index == 2:
        return h + 2*d*(2*a-(2-m)*b), 4*((1+m)*a-b)
    if index == 3:
        return h + 4*c*(b-(1+m)*a), 2*((2-m)*b-2*a)
    raise IndexError(index)


def complete(m):
    """K and E by arithmetic-geometric iteration, with parameter m = k^2."""
    if not 0 <= m < 1:
        raise ValueError(m)
    a, b, correction = D(1), (1-m).sqrt(), m/2
    for j in range(16):
        half = (a-b)/2
        correction += 2**j * half**2
        a, b = (a+b)/2, (a*b).sqrt()
        if abs(half) < D("1e-60"):
            K = PI/(2*a)
            return K, K*(1-correction)
    raise ArithmeticError("AGM did not converge")


def j_coefficients(n):
    """Integer series of q*j = E4^3 / product(1-q^d)^24 through q^n."""
    e4 = [1] + [0]*n
    for d in range(1, n+1):
        for k in range(d, n+1, d):
            e4[k] += 240*d**3
    coeff = e4
    for _ in range(2):
        coeff = [sum(e4[i]*coeff[k-i] for i in range(k+1)) for k in range(n+1)]
    for d in range(1, n+1):
        for _ in range(24):
            for k in range(d, n+1):
                coeff[k] += coeff[k-d]
    return coeff


def fourier(q, coeff):
    """At imaginary tau return j, Im(dj/dtau), d^2j/dtau^2."""
    moments = [sum(c*(i-1)**k*q**(i-1) for i, c in enumerate(coeff))
               for k in range(3)]
    return moments[0], 2*PI*moments[1], -4*PI**2*moments[2]


def theta_parameter(r):
    """Recover m and d(Im tau)/dm from lambda, with r=exp(pi*i*tau)."""
    # lambda = (theta_2 / theta_3)^4. Differentiate with r*d/dr.
    squares = [j*j for j in range(1, 14)]
    pairs = [j*(j+1) for j in range(14)]
    a = sum(r**j for j in pairs)
    b = 1 + 2*sum(r**j for j in squares)
    da = sum(j*r**j for j in pairs)
    db = 2*sum(j*r**j for j in squares)
    m = 16*r*(a/b)**4
    return m, -1/(PI*m*(1+4*(da/a-db/b)))


def period_formula(m, K, E):
    """The rational j(m) and its two ordinary tau derivatives."""
    h = 1-m+m*m
    j = 256*h**3/(m*(1-m))**2
    log1 = 3*(2*m-1)/h - 2/m + 2/(1-m)
    log2 = 6/h - 3*((2*m-1)/h)**2 + 2/m**2 + 2/(1-m)**2
    jm, jmm = j*log1, j*(log1**2+log2)
    A = m*(1-m)*K**2
    Am = K*E-m*K**2
    return j, 4*A*jm/PI, -16*A*(A*jmm+Am*jm)/PI**2


class SevenTests(unittest.TestCase):
    def close(self, x, y):
        self.assertLess(abs(x-y), D("1e-50")*max(1, abs(x), abs(y)))

    def test_symbolic_recovery(self):
        m, a, b, c, d, pi, K, E, Kc, Ec = [
            Polynomial({letter: 1}) for letter in "mabcdpKEHF"]
        n = 1-m

        def form(a, b, c, d):
            return 4*(1+m)*a*c - 4*b*c + 2*(2-m)*b*d - 4*a*d

        # Double the normalized coordinates to keep integer coefficients.
        landed = form(2*Ec-m*Kc, 2*Ec, 2*E, 4*E-2*n*K)
        self.assertEqual(landed, 8*m*n*(K*Ec+Kc*E-K*Kc))
        values = [a, b, c, d]
        for i, x in enumerate(values):
            known = values.copy()
            known[i] = None
            num, den = recovery(m, known, i, pi)
            self.assertEqual(x*den-num, form(*values)-m*n*pi)

    def test_each_missing_perimeter(self):
        with localcontext() as ctx:
            ctx.prec = 70
            for p, q in [(2, 1), (4, 1), (5, 1), (5, 2), (7, 2), (8, 3),
                         (9, 2), (10, 3), (11, 4), (13, 5)]:
                g = p*p+q*q
                axes = [(p*p, q*q), (g, 2*p*q), (g, p*p-q*q), ((p+q)**2, (p-q)**2)]
                lengths = [4*a*complete(1-(D(b)/a)**2)[1] for a, b in axes]
                m = (D(2*p*q)/g)**2
                for i, expected in enumerate(lengths):
                    with self.subTest(p=p, q=q, missing="ABCD"[i]):
                        known = [v/(4*g) if j != i else None for j, v in enumerate(lengths)]
                        num, den = recovery(m, known, i, PI)
                        self.assertGreater(den*(1, -1, -1, 1)[i], 0)
                        self.close(4*g*num/den, expected)

    def test_modular_derivatives(self):
        coeff = j_coefficients(64)
        self.assertEqual(coeff[:4], [1, 744, 196884, 21493760])
        with localcontext() as ctx:
            ctx.prec = 70
            for a, b in [(9, 25), (7, 16), (5, 9), (16, 25), (3, 4)]:
                with self.subTest(m=(a, b)):
                    m = D(a)/b
                    K, E = complete(m)
                    tau_im = complete(1-m)[0]/K
                    r = (-PI*tau_im).exp()
                    parameter, tau_prime_im = theta_parameter(r)
                    self.close(parameter, m)
                    self.close(tau_prime_im, -PI/(4*m*(1-m)*K**2))
                    series = fourier(r*r, coeff)
                    actual = period_formula(m, K, E)
                    for x, y in zip(series, actual):
                        self.close(x, y)
                    # A nome with half the exponent, or q*d/dq, changes the result.
                    self.assertGreater(abs(fourier(r, coeff)[0]-actual[0]), 1)
                    self.assertGreater(abs(series[1]/(2*PI)-actual[1]), 1)

    def test_square_lattice(self):
        with localcontext() as ctx:
            ctx.prec = 70
            m = D("0.5")
            j, first, second = period_formula(m, *complete(m))
            self.assertEqual((j, first), (1728, 0))
            self.assertLess(second, 0)
            for actual, expected in zip(fourier((-2*PI).exp(), j_coefficients(64)),
                                        (j, first, second)):
                self.close(actual, expected)


if __name__ == "__main__":
    unittest.main()
