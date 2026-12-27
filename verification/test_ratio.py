"""Regression and rejection tests for the two exact kernel calculations."""
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
import sys
import unittest

import ratio

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"scripts"))
import generate_ratio as gen


class RatioTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (ROOT/"certificates"/"ratio.json").read_bytes()
        cls.data = ratio.read(cls.raw)

    def test_reproduction(self):
        self.assertEqual(gen.encoded(), self.raw)
        self.assertEqual(ratio.verify(self.data), self.data)

    def test_analytic_inputs(self):
        self.assertEqual(ratio.moment(1), Q(4, 15))
        self.assertEqual(ratio.moment(2), Q(16, 105))
        p, q = ratio.pi_interval()
        self.assertLessEqual(gen.P, p)
        self.assertLessEqual(q, gen.P+gen.DELTA)
        for rec in self.data["roots"].values():
            for n in rec["points"]:
                t = Q(n, 10**24)
                l1, h1 = gen.psi_box(t)
                l2, h2 = ratio.integral(t)
                self.assertLessEqual(max(l1, l2), min(h1, h2))
        for t in (0, 2):
            with self.assertRaises(ArithmeticError):
                gen.psi_box(t)

    def test_moved_roots(self):
        for key in ("a0", "b0", "a1"):
            for shift in (-1, 1):
                bad = deepcopy(self.data)
                rec = bad["roots"][key]
                rec["points"] = [m+shift for m in rec["points"]]
                with self.assertRaisesRegex(ValueError, "strict sign"):
                    ratio.verify(bad)
            bad = deepcopy(self.data)
            bad["roots"][key]["points"][1] += 1
            with self.assertRaisesRegex(ValueError, "width"):
                ratio.verify(bad)

    def test_mutations(self):
        for key in ("A", "C", "relative_gap"):
            bad = deepcopy(self.data)
            bad[key][1] -= 1
            with self.assertRaises(ValueError):
                ratio.verify(bad)
        bad = deepcopy(self.data)
        bad["roots"]["a1"]["integral"][1][1] += 1
        for data in (bad, dict(self.data, root_places=23), dict(self.data, extra=1),
                     dict(self.data, roots={}), dict(self.data, ratio_places=True)):
            with self.assertRaises(ValueError):
                ratio.verify(data)

    def test_strict_json(self):
        for raw in (b'{"A":1,"A":1}', b'[1.1]', b'[NaN]', b'[Infinity]'):
            with self.assertRaises(ValueError):
                ratio.read(raw)


if __name__ == "__main__":
    unittest.main()
