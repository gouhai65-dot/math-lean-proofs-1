"""Independent failure tests for exact data, graph topology, and the box cover."""
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
import sys
import unittest

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
sys.path.insert(0,str(HERE.parent/"scripts"))
import tents
import generate_tents as make


class TentChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data=tents.parse(tents.CERT.read_bytes())

    def test_margins(self):
        tents.margins()

    def test_wave(self):
        for j,k in enumerate([0,1,0,-1,0]):
            a,b=tents.trig(Q(j,4))
            self.assertLessEqual(a,tents.S*k)
            self.assertGreaterEqual(b,tents.S*k)
        for v in [Q(i,512) for i in range(512)]+[Q(-431,199),Q(65,13),Q(271,1000)]:
            a,b=tents.trig(v)
            c,d=make.sine(v)
            self.assertLessEqual(a*make.UNIT,d*tents.S)
            self.assertLessEqual(c*tents.S,b*make.UNIT)

    def test_bracket_signs(self):
        lo,hi=tents.roots(self.data)
        self.assertLess(hi-lo,Q(1,10**14))
        for index in (0,1):
            d=deepcopy(self.data)
            d["left_numerators"][index]+=1
            with self.assertRaises(ValueError):
                tents.roots(d)

    def test_box_cover(self):
        tree=self.data["subdivision"]
        self.assertEqual(tents.band(tree)[0],62)
        for invalid in ("", ".", tree+"u", tree[:-1], "x"+tree, "H"*50):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                tents.band(invalid)

    def test_invalid_json(self):
        raw=tents.CERT.read_bytes()
        for invalid in (b"{}",raw.replace(b'"format":',b'"format":true,"format":'),
                        raw.replace(b'tent-v1',b'tent-v2'),b' '*20001):
            with self.assertRaises(ValueError):
                tents.parse(invalid)

    def test_walk_counts(self):
        actual=tents.graph()
        tents.compare(self.data["walks"],actual)
        for k,v in {"cells_sha256":"0"*64,"start":[32,364],"edges":7725.0,
                    "side":513,"margin":"1/1001","component":3431}.items():
            bad={**actual,k:v}
            with self.subTest(key=k),self.assertRaises(ValueError):
                tents.compare(bad,actual)
        n=int(actual["returns"]["800"])
        self.assertEqual(n.bit_length(),923)
        bad=deepcopy(actual)
        bad["returns"]["800"]=str(n+1)
        with self.assertRaises(ValueError):
            tents.compare(bad,actual)

    def test_binary_transitions(self):
        for x in (0,1,254,255,256,257,510,511):
            for y in (0,255,256,511):
                source=512*x+y
                for target in make.children(source):
                    self.assertIn(source,make.parents(target))
                    i,j=divmod(target,512)
                    self.assertEqual(x,256*(x//256)+i//2)
                    self.assertEqual(y,256*(y//256)+j//2)


if __name__=="__main__":
    unittest.main()
