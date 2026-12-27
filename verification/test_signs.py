"""Positive controls and faults for both certificate implementations."""
from copy import deepcopy
from fractions import Fraction as F
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"scripts"))
import generate_signs as gen
import verify_signs as audit


class CertificateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = (Path(__file__).resolve().parents[1]/"certificates"/"signs.json").read_bytes()
        cls.good = audit.parse(cls.raw)
        cls.proved = audit.reconstruct()

    def test_regeneration(self):
        expected = (json.dumps(gen.generate(), sort_keys=True, indent=2)+"\n").encode()
        self.assertEqual(expected, self.raw)
        audit.compare(self.good, self.proved)

    def test_changed_claims(self):
        for field, wrong in (
            ("parameters", [3, 76]), ("K", 95851), ("positive_from", 3074),
            ("theta_over_1792", [487, 493]), ("prefix_length", 19276),
            ("digits_sha256", "0"*64), ("cutoff_bits", 47639),
            ("anchor_lower_bits", []), ("last14", "11111111110111"),
            ("first_negative", 95848), ("fold_clearance_per_mille", 272),
        ):
            with self.subTest(field=field):
                bad = deepcopy(self.good)
                bad["windows"][3][field] = wrong
                with self.assertRaises(ValueError):
                    audit.compare(bad, self.proved)

    def test_changed_witnesses(self):
        for field in ("large", "levels", "anchor_indices", "phase_gaps"):
            with self.subTest(field=field):
                bad = deepcopy(self.good)
                a = bad["windows"][3][field]
                if field == "large":
                    a[-1][-1] -= 1
                else:
                    a[0] += 1
                with self.assertRaises(ValueError):
                    audit.compare(bad, self.proved)

    def test_shape_and_types(self):
        for raw in (b'{"n":1278,"n":1278}', b'{"K":12.0}', b'[NaN]', b'[Infinity]'):
            with self.assertRaises(ValueError):
                audit.parse(raw)
        with self.assertRaises(ValueError):
            audit.compare({"n": True}, {"n": 1})
        for changed in (self.good["windows"][:-1], self.good["windows"][::-1]):
            with self.assertRaises(ValueError):
                audit.compare(dict(self.good, windows=changed), self.proved)
        with self.assertRaises(ValueError):
            audit.compare(dict(self.good, extra=0), self.proved)

    def test_strict_start(self):
        # The squared ratio is exactly 2^80. Equality at gain 16 fails.
        self.assertEqual(gen.startup(1000 << 40, 379, 100), 85)
        self.assertEqual(gen.startup((1000 << 40)+1, 379, 100), 84)
        self.assertEqual(gen.startup((1000 << 40)-1, 379, 100), 85)

    def test_boundary_and_crossing(self):
        for c in (3*audit.SCALE//8, 7*audit.SCALE//8):
            for x, y in ((c, c+1), (c-1, c), (c-1, c+1), (c, c)):
                with self.assertRaises(ValueError):
                    audit.interval_sign(x, y)
            left, right = audit.interval_sign(c-2, c-1), audit.interval_sign(c+1, c+2)
            self.assertEqual(left[1], 1)
            self.assertEqual(right[1], 1)
            self.assertNotEqual(left[0], right[0])

    def test_terminal_phase(self):
        end, times, points, _, lo, hi = gen.data(3, 6)
        step = F(1, 1792 << end)
        for x, y in ((742, 750), (743, 749)):
            with self.assertRaisesRegex(ValueError, "final half-turn"):
                audit.suffix(end, times[-1], x, y)
            with self.assertRaisesRegex(ValueError, "terminal phase"):
                gen.suffix(lo+(x-743)*step, hi+(y-750)*step, points[-2], end, 1, 0)

    def test_insufficient_margins(self):
        low = 1 << 140
        with self.assertRaisesRegex(ValueError, "early tail"):
            audit.certify_levels([100], 200, 1 << 50, [low], [low], 0, [0])
        with self.assertRaisesRegex(ValueError, "other terms"):
            audit.certify_levels([100], 200, 1 << 110, [low], [low], 0, [low//1000+1])
        with self.assertRaisesRegex(ValueError, "previous terms"):
            audit.certify_levels([100], 200, (1 << 51), [low], [low], 0, [0])
        # The group limit is sufficient: 0.095/1000 + 2^-46 < 1/10000.
        start = audit.certify_levels([100], 200, 1 << 110, [1000*low],
                                     [1000*low], 0, [low])
        self.assertTrue(0 < start < 100)
        with self.assertRaisesRegex(ValueError, "fold value"):
            audit.folds([5], [0, 33], 10, 1, 2)

    def test_rational_constants(self):
        for y, c in ((F(1, 2), F(21, 100)), (F(1, 8), F(38, 100))):
            z = F(33, 7)*y
            factor = F(96, 105)*(1-F(8, 99)*z*z)
            self.assertGreater(factor, 0)
            self.assertGreater(factor**2 * F(5, 7)**5, c**2)
        e = F(1, 1 << 14)
        r = 6*(F(1, 56)-e)
        self.assertGreater(r-r**3/6-F(7, 80), F(18, 1000))
        self.assertGreater(4*(F(7, 8)-F(5, 7)-e)-F(7, 20), F(18, 1000))
        self.assertGreater(4*(F(3, 7)-F(3, 8))-F(7, 40), F(18, 1000))
        self.assertGreater(1-F(22, 7*64)**2/2, F(499, 500))
        self.assertGreater(F(209, 1000 << 35), F(1, 1 << 38))
        self.assertLess(F(32*22, 105*7), 1)
        self.assertLess(F(16*8, 7)+32, 51)


if __name__ == "__main__":
    unittest.main()
