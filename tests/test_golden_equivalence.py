#!/usr/bin/env python3
"""Wave 3A golden equivalence gate (18 passing + 0 Phase-2 xfails)."""

import json
import os
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tests"))
from freeze_goldens import GOLDEN_DIR, rpt_body_sha256, run_case, run_rpt  # noqa: E402
from manifest import GOLDEN_CASES, KNOWN_PHASE2_XFAILS  # noqa: E402


class GoldenEquivalenceTest(unittest.TestCase):
    def test_all_18_golden_cases_byte_identical(self):
        with open(os.path.join(GOLDEN_DIR, "rpt_body_sha256.json"), "r", encoding="utf-8") as fh:
            expected_rpt_shas = json.load(fh)
        self.assertEqual(len(GOLDEN_CASES), 18)
        for case in GOLDEN_CASES:
            cid = case["case_id"]
            gold_json_path = os.path.join(GOLDEN_DIR, f"{cid}.json")
            self.assertTrue(os.path.isfile(gold_json_path), f"Missing golden: {gold_json_path}")
            with open(gold_json_path, "rb") as fh:
                gold_bytes = fh.read()
            with tempfile.TemporaryDirectory(prefix=f"lde_eq_{cid}_") as tmpdir:
                out_json = os.path.join(tmpdir, f"{cid}.json")
                proc = run_case(case, out_json, report_dir=None)
                self.assertEqual(
                    proc.returncode,
                    0,
                    f"{cid} json failed (rc={proc.returncode}):\n{proc.stderr[-1500:]}",
                )
                with open(out_json, "rb") as fh:
                    actual_bytes = fh.read()
                self.assertEqual(
                    actual_bytes,
                    gold_bytes,
                    f"Byte drift detected in golden JSON for {cid}!",
                )
                rproc = run_rpt(case, tmpdir)
                self.assertEqual(
                    rproc.returncode,
                    0,
                    f"{cid} rpt failed (rc={rproc.returncode}):\n{rproc.stderr[-1500:]}",
                )
                self.assertEqual(
                    rpt_body_sha256(tmpdir),
                    expected_rpt_shas[cid],
                    f"Report body SHA-256 drift detected for {cid}!",
                )

    def test_known_phase2_xfails_still_fail_loud_as_expected(self):
        if not KNOWN_PHASE2_XFAILS:
            return
        for case in KNOWN_PHASE2_XFAILS:
            cid = case["case_id"]
            with tempfile.TemporaryDirectory(prefix=f"lde_xfail_{cid}_") as tmpdir:
                out_json = os.path.join(tmpdir, f"{cid}.json")
                proc = run_case(case, out_json, report_dir=None)
                self.assertNotEqual(proc.returncode, 0, f"{cid} unexpectedly passed!")
                combined = proc.stdout + "\n" + proc.stderr
                self.assertIn(
                    case["expected_error"],
                    combined,
                    f"{cid} failed with unexpected error:\n{combined[-1500:]}",
                )


if __name__ == "__main__":
    unittest.main(verbosity=2)
