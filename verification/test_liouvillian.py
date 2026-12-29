"""Exact checks on examples and the statement inventory, using only Python's library.

High-order estimates and statements with quantifiers over C need the paper proofs.
All polynomial calculations below are over Q in increasing order of exponents.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
import json
from math import gcd, lcm, prod
from pathlib import Path
import re
import unittest


ROOT = Path(__file__).resolve().parents[1]
PUBLIC = (ROOT / "docs/liouvillian/RESULTS.json").is_file()
DOC = ROOT / "docs/liouvillian" if PUBLIC else ROOT
PAPER = ROOT / "papers/liouvillian" if PUBLIC else ROOT / "Paper"
REPLAY = ROOT / "scripts/liouvillian" if PUBLIC else ROOT / "Verification/Upstream"


def trim(a):
    out = list(a)
    while out and out[-1] == 0:
        out.pop()
    return tuple(out)


def plus(*polys):
    out = [0] * max(map(len, polys))
    for f in polys:
        for j, v in enumerate(f):
            out[j] += v
    return trim(out)


def scale(c, f):
    return trim(c*v for v in f)


def times(f, g):
    out = [0] * (len(f)+len(g))
    for i, a in enumerate(f):
        if a:
            for j, b in enumerate(g):
                out[i+j] += a*b
    return trim(out)


def power(f, n):
    out = (1,)
    for _ in range(n):
        out = times(out, f)
    return out


def diff(f):
    return trim(j*f[j] for j in range(1, len(f)))


def at(f, x):
    out = 0
    for a in reversed(f):
        out = x*out+a
    return out


def primitive(f):
    """Clear denominators and remove integer content, up to sign."""
    d = lcm(*(c.denominator for c in f))
    a = [int(d*c) for c in f]
    t = gcd(*a)
    return tuple(c//t for c in a)


def common(f, g):
    f, g = primitive(f), primitive(g)
    while g:
        while len(f) >= len(g):
            u, v = f[-1], g[-1]
            f = primitive(plus(scale(v, f), (0,)*(len(f)-len(g))+scale(-u, g)))
        f, g = g, f
    return scale(Q(1, f[-1]), f) if f else ()


def binomial(n, c=1):
    return (-c,)+(0,)*(n-1)+(1,)


def minors(nodes, signs):
    """Expand along the last column with Vandermonde cofactors."""
    for rows in combinations(range(len(nodes)), len(nodes)-1):
        f = ()
        for i, k in enumerate(rows):
            others = [nodes[r] for r in rows if r != k]
            w = (-1)**i * prod(others) * prod(v-u for u, v in combinations(others, 2))
            f = plus(f, scale(w, (-1,)+(0,)*(nodes[k]-1)+(signs[k],)))
        yield f


def minor_gcd(nodes, signs):
    g = ()
    for f in minors(nodes, signs):
        g = common(g, f)
    return g


def words(bound, length):
    for n in range(length+1):
        yield from product(range(1, bound+1), repeat=n)


def contains(schedule, pattern):
    return any(all(schedule[i] >= w for i, w in zip(idx, pattern))
               for idx in combinations(range(len(schedule)), len(pattern)))


def graph(pattern, b):
    """Build full reachability sets for Proposition 9.4's equality case."""
    rows = []
    for j, w in enumerate(pattern):
        copies = 1 if j+1 == len(pattern) else 1+(b-pattern[j+1])//w
        lower = set(range(len(rows)))
        for _ in range(copies):
            reach = lower | set(range(len(rows), len(rows)+w))
            rows.extend([reach]*w)
    return rows


class Examples(unittest.TestCase):
    def test_vandermonde_power_path(self):
        # 41.2. A repeated degree and an extra polynomial chosen independently.
        for m in range(2, 8):
            for nodes in ((1, m, m+1), (1, m, m*m, m*m+1),
                          (1, m, m*m, m**3, m**3+1)):
                self.assertEqual(minor_gcd(nodes, (1,)*len(nodes)),
                                 power((-1, 1), len(nodes)-1))

    def test_vandermonde_ratios_and_phases(self):
        for u in (1, 2, 4):
            for v in (13, 14, 17):
                a = (u, 2*u, 3*u, v)
                d = gcd(*a)
                self.assertEqual(minor_gcd(a, (1,)*4), power(binomial(d), 3))
                self.assertEqual(minor_gcd(a, tuple((-1)**i for i in a)),
                                 power(binomial(d, (-1)**d), 3))
                self.assertEqual(minor_gcd(a, (1, -1, 1, 1)), (1,))

    def test_phase_compatibility(self):
        # Two negative target values with odd versus even reduced exponents.
        for m in range(1, 12):
            a, b = m*(m+1), m*(m+3)
            f, g = binomial(a, -1), binomial(b, -1)
            h = binomial(m, -1) if m % 2 == 0 else (1,)
            self.assertEqual(common(f, g), h)
            self.assertEqual(common(power(f, 2), power(g, 3)), power(h, 2))

    def test_periodic_top_coefficient(self):
        for m in range(1, 14):
            for d in (1, m, m*m):
                self.assertEqual(common(binomial(2*d), binomial(m*d)),
                                 binomial(d*gcd(2, m)))

    def test_double_roots(self):
        for m in range(2, 12):
            for d in (1, m):
                f = plus(binomial(m*d), scale(-m, binomial(d)))
                h = common(f, diff(f))
                self.assertEqual(h, binomial(d))
                self.assertEqual(common(h, diff(h)), (1,))
                self.assertEqual(common(h, diff(diff(f))), (1,))

    def test_height_threshold(self):
        for k in range(1, 8):
            m = 2**k
            b = 2**(m*k)
            self.assertEqual(b, m**m)
            f = (1-m, 1)+(0,)*(m-2)+(-Q(1, b),)
            self.assertEqual((at(f, m), at(diff(f), m)), (0, 0))
            self.assertEqual(at(diff(diff(f)), m), -Q(m-1, m))

    def test_spherical_recurrence(self):
        # F_j=A_j(t)sin x+B_j(t)cos x, t=1/x. The product of the
        # two wave polynomials equals A_j^2+B_j^2.
        u, v = ((), (1,)), ((1,), ())
        for j in range(11):
            w = tuple(plus((0,)+scale(2*j+1, b), scale(-1, a))
                      for a, b in zip(u, v))
            a, b = w
            det = plus(times(a, v[1]), scale(-1, times(b, v[0])))
            self.assertEqual(det, (1,))
            norm = plus(times(a, a), times(b, b))
            self.assertEqual(len(norm)-1, 2*(j+1))
            self.assertEqual(norm[0], 1)
            self.assertEqual(common(norm, diff(norm)), (1,))
            u, v = v, w

    def test_cayley_inverse_symmetry(self):
        # R=(1+iP)/(1-iP). The numerator difference after inversion
        # and clearing denominators is 2i(P(t)+P(-t)).
        for p in product(range(-2, 3), repeat=4):
            if not any(p[1:]):
                continue
            neg = tuple(a*(-1)**i for i, a in enumerate(p))
            self.assertEqual(plus(p, neg) == (), not any(p[::2]))
        for m in range(1, 24):
            f = binomial(2*m, -1)
            self.assertEqual(common(f, diff(f)), (1,))

    def test_schedules_by_reachable_sets(self):
        for b in range(1, 4):
            for pattern in words(b, 3):
                if not pattern:
                    continue
                rows = graph(pattern, b)
                for s in words(b, 4):
                    known = set()
                    for w in s:
                        known = {i for i, reach in enumerate(rows)
                                 if len(reach-known) <= w}
                    self.assertEqual(len(rows)-1 in known, contains(s, pattern))

    def test_support_threshold(self):
        # Minimize the adjacent layer constraints by enumeration.
        for b in range(1, 5):
            for r in words(b, 4):
                if not r:
                    continue
                want = r[-1]+sum(max(x, b+1-y) for x, y in zip(r, r[1:]))
                feasible = (sum(u) for u in product(*(range(w, b+1) for w in r))
                            if all(x+y > b for x, y in zip(u, r[1:])))
                self.assertEqual(min(feasible), want)
                self.assertGreaterEqual(len(graph(r, b)), want)

    def test_ray_multiplicity(self):
        # Count positive integer and square-root labels separately,
        # including coincidences. Radii have exact rational q-th powers.
        for q in range(2, 6):
            for d in range(1, q):
                for x in [Q(1, 3), Q(1), Q(11, 5), Q(7, 2), Q(4)]:
                    n = int(x**q)
                    other = int(x**d)
                    repeated = sum(any(k**d == l**q for l in range(1, other+1))
                                   for k in range(1, n+1))
                    g = gcd(q, d)
                    self.assertEqual(repeated, int(x**g))
                    distinct = len({k**d for k in range(1, n+1)} |
                                   {l**q for l in range(1, other+1)})
                    self.assertEqual(distinct+repeated, n+other)


class Inventory(unittest.TestCase):
    def test_locations(self):
        data = json.loads((DOC/"RESULTS.json").read_text(encoding="utf-8"))
        raw = (PAPER/"article.inc").read_bytes()
        self.assertEqual(sha256(raw).hexdigest(), data["article_sha256"])
        src = raw.decode("utf-8").splitlines()
        groups = {x["id"] for x in data["groups"]}
        self.assertEqual(len(groups), 29)
        self.assertEqual(len(data["sections"]), 42)
        seen = []
        for s in data["entries"]:
            a, b = s["lines"]
            self.assertIn("\\begin{"+s["kind"]+"}", src[a-1])
            self.assertIn("\\end{"+s["kind"]+"}", src[b-1])
            self.assertTrue(set(s["groups"]) <= groups)
            self.assertGreater(min(s["pages"].values()), 0)
            seen.append(s["number"])
        self.assertEqual(len(set(seen)), 178)
        self.assertEqual(len(seen), 178)

    def test_declaration_coverage(self):
        data = json.loads((DOC/"RESULTS.json").read_text(encoding="utf-8"))
        audit = json.loads((REPLAY/"replay.json").read_text(encoding="utf-8"))
        mods = data["lean"]["modules"]
        self.assertEqual(len(mods), 82)
        keys = {m+"."+t for m, names in mods.items() for t in names}
        self.assertEqual(len(keys), 804)
        for g in data["groups"]:
            self.assertTrue(set(g["lean"]) <= keys)
        ns = "ExactResults.Liouvillian" if PUBLIC else "Liouvillian."
        src = (ROOT/("lean" if PUBLIC else "Lean")/"Audit.lean").read_text(encoding="utf-8")
        actual = set(re.findall(r"^#print axioms "+re.escape(ns)+r"(\S+)", src, re.M))
        self.assertEqual(actual, keys if PUBLIC else {k.split(".", 1)[1] for k in keys})
        wrappers = data["lean"]["replay"]["wrappers"]
        self.assertEqual(wrappers, audit["wrappers"])
        self.assertEqual(len(wrappers), 33)
        self.assertEqual(len(audit["axioms"]), 838)
        self.assertTrue(set(wrappers) <= set(audit["axioms"]))
        for axioms in audit["axioms"].values():
            self.assertTrue(set(axioms) <= {"propext", "Classical.choice", "Quot.sound"})


if __name__ == "__main__":
    unittest.main()
