"""Check the public command-line interfaces as well as their exact self-tests."""
import json
from pathlib import Path
import subprocess
import sys
import unittest


def run(name, *args):
    script = Path(__file__).resolve().parents[1] / "scripts" / "ellipses" / (name + ".py")
    return subprocess.check_output([sys.executable, "-B", str(script), *args], encoding="utf-8")


class EllipseCalculators(unittest.TestCase):
    def test_reconstruction(self):
        data = json.loads(run("check_rational"))
        self.assertEqual(data["exact"]["degree_three"], 355)
        self.assertEqual(data["exact"]["quartets"], 711)
        self.assertEqual(data["exact"]["grouping"], 118)
        self.assertEqual(len(data["interval"]), 5)
        groups = [json.loads(s) for s in run("rational_classes").splitlines()]
        self.assertEqual(groups[1]["squared_directions"],
                         [["5/32", "125/128"], ["3/128", "27/32"]])
        self.assertEqual(groups[2]["squared_directions"], [["1/2"]])

    def test_generators(self):
        cases = json.loads(run("rational_ideal"))
        self.assertEqual(cases[1]["conditional_on_H"]["perimeters_only_trdeg"], 7)
        self.assertEqual(cases[0]["generators"][-1],
                         {"X1*X3": "1", "X2*X3": "-25/41", "X2*X4": "17/41",
                          "X1*X4": "-25/41", "P": "-576/41"})
        data = json.loads(run("square_ideal"))
        self.assertEqual(data["cross_checked_rational_inputs"], 12)
        self.assertEqual(data["landen"]["generators"][-1],
                         {"X1": "9/10", "X2": "-7/4", "X3": "1"})

    def test_parameter_ambiguity(self):
        seen = set()
        for p in range(3, 14):
            # u = 1/p, t = u^2 and the CLI takes the squared axis ratio t^2.
            group = json.loads(run("rational_classes", f"1/{p**4}"))
            shapes = {t for pair in group["rational_axis_ratios"] for t in pair}
            self.assertEqual(len(shapes), 4)
            self.assertTrue(shapes.isdisjoint(seen))
            seen.update(shapes)
            other = json.loads(run("rational_classes", f"{(p-1)**4}/{(p+1)**4}"))
            self.assertEqual(shapes, {t for pair in other["rational_axis_ratios"] for t in pair})


if __name__ == "__main__":
    unittest.main()
