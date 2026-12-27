"""Exercise both finite sign checks, altered certificates and the digit recursion."""
from fractions import Fraction
from itertools import islice
import json
import sys
from pathlib import Path
import unittest

import flint

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"scripts"))
import binary_cf
import generate_flint


def dataset():
    return json.loads(generate_flint.CERT.read_bytes())


def direct(code, r):
    z, cmd = divmod(code,4)
    a, b = 0, z+1
    while b % 2 == 0:
        b //= 2
        a += 1
    b //= 2
    if cmd == 0:
        r[z] = 0
    elif cmd == 1:
        r[a] = 1+r.get(b,0)
    elif cmd == 2:
        direct(a,r)
        direct(b,r)
    else:
        for _ in range(r.get(a,0)):
            direct(b,r)


class FlintTests(unittest.TestCase):
    def test_regeneration(self):
        self.assertEqual(generate_flint.payload(), generate_flint.CERT.read_bytes())

    def test_interval_route(self):
        self.assertEqual(flint.check(dataset()), Fraction(71,125))

    def test_inflated_entry(self):
        d = dataset()
        d["terms"][6]["gt"] = "11/2"
        with self.assertRaises(ValueError):
            flint.check(d)

    def test_repeated_nonunit(self):
        d = dataset()
        d["terms"][-1] = d["terms"][-2]
        with self.assertRaises(ValueError):
            flint.check(d)

    def test_tail_and_basis(self):
        for k,v in (("upper_unit_tail",["0","0"]),("upper_nonunit_weight","1/1000"),
                    ("basis",["1","beta"]),("lower_pi_squared_times_limit","1")):
            d = dataset()
            d[k] = v
            with self.assertRaises(ValueError):
                flint.check(d)

    def test_frozen_count(self):
        for code in range(150):
            for x in range(5):
                r = {0:x}
                direct(code,r)
                self.assertEqual(binary_cf.evaluate(code,x), r[0]%2)

    def test_cylinders(self):
        word = list(islice(binary_cf.digits(),120))
        self.assertEqual([i+1 for i,a in enumerate(word) if a == 2], [6,42,110])
        lo, hi = binary_cf.cylinder(120)
        self.assertEqual(hi.numerator*lo.denominator - lo.numerator*hi.denominator,1)
        self.assertLess(hi-lo,Fraction(1,10**51))
        lo0, hi0 = binary_cf.cylinder(20)
        self.assertTrue(lo0 < lo < hi < hi0)


if __name__ == "__main__":
    unittest.main()
