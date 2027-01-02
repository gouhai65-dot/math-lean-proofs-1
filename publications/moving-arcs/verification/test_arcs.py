"""Adversarial and boundary tests for the arc checks."""
import json
import unittest

import arcs
import arc_search


def example():
    return dict(steps=6, misses=2, maximum=58,
                prices=[1, 1, 2, 3, 6], starts=[0, 4, 6, 0, 0, 0])


class ArcTests(unittest.TestCase):
    def test_six(self):
        row = example()
        self.assertEqual(arcs.witness(6, 2, row), 58)
        for extra, failed in ((0, [33, 34, 53, 54, 61, 62]), (1, [34, 53, 54, 61, 62])):
            costs = arcs.cell_costs(row["starts"], extra)
            self.assertEqual([i for i, k in enumerate(costs) if k > 2], failed)

    def test_endpoint_range_additions(self):
        for starts in ([0], [1], [3, 0], [5, 3, 0, 1], [30, 7, 4, 3, 1]):
            size = 1 << len(starts)
            for extra in (0, 1):
                direct = [sum((x-a) % (size >> i) > (size >> (i+1)) + (extra if i == 0 else 0)
                              for i, a in enumerate(starts)) for x in range(size)]
                self.assertEqual(arcs.vertices(starts, extra), direct)

    def test_corrupt_price(self):
        for bad in (-1, True, 0, 2.5, "0", 30):
            row = example()
            row["prices"][0] = bad
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                arcs.witness(6, 2, row)

    def test_wrong_score_or_length(self):
        for key, bad in (("steps", 4), ("misses", 1), ("maximum", 59),
                         ("starts", [0]*5), ("prices", [1, 1, 2, 3])):
            row = example()
            row[key] = bad
            with self.subTest(key=key), self.assertRaises(ValueError):
                arcs.witness(6, 2, row)

    def test_corrupt_start(self):
        for bad in (64, -1, False, 0.0, 7):
            row = example()
            row["starts"][0] = bad
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                arcs.witness(6, 2, row)

    def test_missing_row(self):
        obj = json.loads(arcs.CERT.read_bytes())
        del obj["small"][2]
        with self.assertRaises(ValueError):
            arcs.verify(obj)

    def test_thresholds(self):
        jumps = arcs.changes(7)
        self.assertEqual(jumps, [1, 2, 4, 9, 32, 396, 73071, 2659344814])
        self.assertEqual(arcs.formula(8, 4, jumps), 254)
        self.assertEqual(arcs.formula(8, 5, jumps), 256)
        self.assertEqual(arcs.formula(7, 100, jumps), 128)

    def test_small_continuum(self):
        self.assertEqual(arc_search.solve(4), (192, (8, 16, 16, 16)))


if __name__ == "__main__":
    unittest.main()
