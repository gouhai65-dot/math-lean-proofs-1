"""Exact sign certificate for the one-digit variation. Uses integers and fractions only."""
from fractions import Fraction as Q
import json
import argparse
from hashlib import sha256
from pathlib import Path
from dataclasses import dataclass


@dataclass(frozen=True)
class Golden:
    # a + b*phi, phi^2 = 1 + phi
    a: Q
    b: Q = Q(0)

    def __post_init__(self):
        object.__setattr__(self, "a", Q(self.a))
        object.__setattr__(self, "b", Q(self.b))

    def __neg__(self):
        return Golden(-self.a, -self.b)

    def __add__(self, other):
        y = golden(other)
        return Golden(self.a + y.a, self.b + y.b)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-golden(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        y = golden(other)
        z = self.b * y.b
        return Golden(self.a * y.a + z, self.a * y.b + self.b * y.a + z)

    __rmul__ = __mul__

    def conjugate(self):
        return Golden(self.a + self.b, -self.b)

    def norm(self):
        return self.a**2 + self.a * self.b - self.b**2

    def inv(self):
        c, n = self.conjugate(), self.norm()
        return Golden(c.a / n, c.b / n)

    def __truediv__(self, other):
        return self * golden(other).inv()

    def __rtruediv__(self, other):
        return self.inv() * other

    def __pow__(self, n):
        if n < 0:
            return self.inv() ** (-n)
        if n == 0:
            return Golden(1)
        x = self ** (n // 2)
        return x * x if n % 2 == 0 else x * x * self

    def positive(self):
        # 2*(a + b phi) = (2a + b) + b sqrt(5).
        x, y = 2*self.a+self.b, self.b
        if y >= 0:
            return x > 0 or (x <= 0 and 5*y*y > x*x)
        return x > 0 and x*x > 5*y*y

    def __lt__(self, other):
        return (golden(other)-self).positive()

    def __gt__(self, other):
        return (self-other).positive()

    def pair(self):
        return [str(self.a), str(self.b)]


def golden(x):
    return x if isinstance(x, Golden) else Golden(x)


phi = Golden(0, 1)
beta = 1 / phi
w = 2*phi-1


def variation(u):
    n = u.norm()
    return 5/(u*n*n) * ((1-u**2/((1+w)*n))**-2 - 1)


def certificate():
    assert phi**2 == 1+phi and w**2 == Golden(5)
    lowers = [17, -28, 45, -72, 126, -162, 547, -215, -39]
    nonunit = [(3, 1, 146), (5, 2, 76), (8, 3, 51), (13, 5, 30), (21, 8, 19)]
    table = []
    for k, a in enumerate(lowers, -6):
        u = phi**k
        d = variation(u)
        assert u.norm() == (-1 if k % 2 else 1)
        assert d > Q(a, 100)
        table.append({"unit_power": k, "variation": d.pair(), "gt": str(Q(a, 100))})
    for m, b, a in nonunit:
        u = m+b*beta
        d = variation(u)
        assert abs(u.norm()) > 1 and d > Q(a, 100)
        table.append({"mb": [m, b], "norm": int(u.norm()), "variation": d.pair(),
                      "gt": str(Q(a, 100))})
    assert (5*phi**3)**2 * beta < 17**2
    ut = 5*(beta**3+beta**8)/(1-beta)
    assert ut < Q(338, 100)
    small = []
    for b in range(-3, 4):
        for m in range(-5, 6):
            u = m+b*beta
            if not u < 1 and u < phi:
                small.append((m,b,int(u.norm())))
    assert sorted(abs(row[2]) for row in small) == [1,4,5,9]
    # Monotone integral bound starting at b=4. Every square root below
    # is bounded from below by a checked rational.
    wl = Q(2236,1000)
    assert wl**2 < 5
    norm_sum = Q(1,32)+1/(25*wl)+Q(1,243)
    for sign, rad in [(-1, Q(2818,1000)), (1, Q(3153,1000))]:
        a = 4*wl+sign
        assert rad*rad < a
        norm_sum += 1/(a*a*rad) + 2/(3*wl*a*rad)
    assert norm_sum < Q(86,1000)
    lower = Q(sum(lowers)+sum(a for _,_,a in nonunit)-338, 100) - 17*Q(86, 1000)
    assert lower > Q(1,2)
    return {"basis": ["1", "phi"], "terms": table, "small_orbits": small,
            "upper_unit_tail": ut.pair(), "upper_nonunit_weight": str(norm_sum),
            "lower_pi_squared_times_limit": str(lower)}


CERT = Path(__file__).resolve().parents[1] / "certificates" / "flint.json"


def payload():
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    return (json.dumps(certificate(), indent=2)+"\n").encode("ascii")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--check", action="store_true")
    group.add_argument("--output", type=Path)
    args = parser.parse_args()
    data = payload()
    if args.check:
        if data != CERT.read_bytes():
            raise ValueError("Certificate mismatch")
        print("Regenerated", sha256(data).hexdigest())
    elif args.output:
        with args.output.open("xb") as f:
            f.write(data)
    else:
        print(data.decode("ascii"),end="")


if __name__ == "__main__":
    main()
