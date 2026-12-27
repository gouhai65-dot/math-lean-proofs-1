"""Negative tests for the trusted-file manifest, links and Lean audit parser."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"scripts"))
from check import parse_manifest, check_links
from check_lean import audit_report, inventory


class ManifestTests(unittest.TestCase):
    def test_entry(self):
        line = "0"*64+"  papers/p/en.pdf"
        self.assertEqual(parse_manifest(line), {"papers/p/en.pdf":"0"*64})

    def test_duplicate(self):
        line = "a"*64+"  notes.md\n"
        with self.assertRaises(ValueError):
            parse_manifest(line*2)

    def test_invalid_paths(self):
        for bad in ("../file", "/root", "./file", "file//name", "SHA256SUMS", "a/../b", "a\\b"):
            with self.subTest(path=bad), self.assertRaises(ValueError):
                parse_manifest("a"*64+"  "+bad)

    def test_removed_target(self):
        entries = {"docs/guide.md","README.md"}
        check_links("docs/guide.md","[index](../README.md)",entries)
        with self.assertRaises(ValueError):
            check_links("docs/guide.md","[index](../absent.md)",entries)


class ProofAuditTests(unittest.TestCase):
    def test_inventory(self):
        names, _ = inventory()
        self.assertIn("ExactResults.Angular.base_nine",names)
        self.assertIn("ExactResults.Endpoint.no_density_including_endpoint",names)
        self.assertIn("ExactResults.CantorFourier.rational_projection",names)
        self.assertIn("ExactResults.NullObservers.good_area_zero",names)
        self.assertIn("ExactResults.Weight.minimum_spaced",names)
        self.assertIn("ExactResults.Concatenation.transfer_blocks",names)
        self.assertIn("ExactResults.Records.sqrt_bound",names)
        self.assertIn("ExactResults.Returns.critical_growth",names)
        self.assertIn("ExactResults.Chains.all_scales",names)
        self.assertIn("ExactResults.Escape.growth_ceiling",names)
        self.assertIn("ExactResults.ArcWindows.sharp_circle",names)
        self.assertIn("ExactResults.ArcBoundary.sharp_threshold",names)
        self.assertIn("ExactResults.TolerantArcs.maximum",names)
        self.assertIn("ExactResults.Coverage.full_iff",names)
        self.assertIn("ExactResults.Binomial.low_iff",names)
        self.assertIn("ExactResults.Determinants.sharp_integer",names)
        self.assertIn("ExactResults.Determinants.total_loss",names)

    def test_wrapping(self):
        report = "'test' depends on axioms:\n [propext,\n Quot.sound]\n"
        self.assertEqual(audit_report(report,{"test"}), {"test":["Quot.sound","propext"]})

    def test_reject_unlisted_dependency(self):
        with self.assertRaises(ValueError):
            audit_report("'test' depends on axioms: [Unlisted]\n",{"test"})

    def test_incomplete_or_repeated(self):
        report = "'test' does not depend on any axioms\n"
        for data in ("", report*2, report+"warning\n"):
            with self.assertRaises(ValueError):
                audit_report(data,{"test"})


if __name__ == "__main__":
    unittest.main()
