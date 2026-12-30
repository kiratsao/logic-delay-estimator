#!/usr/bin/env python3
"""Run all Phase 1 + Wave 2A/2B/3A/3B/4A/4B/5A/5B/5C gates with strict ResourceWarning checking."""

import argparse
import os
import sys
import time
import unittest
import warnings

TESTS_DIR = os.path.dirname(os.path.abspath(__file__))
if TESTS_DIR not in sys.path:
    sys.path.insert(0, TESTS_DIR)

MODULES = (
    "test_architecture_gates",
    "test_golden_equivalence",
    "test_determinism",
    "test_phase2a_frontend",
    "test_phase2b_frontend",
    "test_phase3a_comb",
    "test_phase3b_bool_arith",
    "test_phase4a_cache",
    "test_phase4b_parallel_live_sta",
    "test_phase5_sta_ux",
    "test_phase5b_eval_gates",
    "test_phase5c_modeling",
    "test_pr2_review_round1",
    "test_pr2_review_round2",
    "test_pr2_review_round3",
    "test_pr2_review_round4",
    "test_pr2_review_round5",
    "test_pr2_review_round6",
    "test_pr2_review_round7",
    "test_pr2_review_round8",
    "test_pr2_review_round9",
    "test_pr2_review_round10",
    "test_pr2_review_round11",
    "test_pr2_review_round12",
    "test_pr2_review_round13",
    "test_pr2_review_round14",
    "test_pr2_review_round15",
    "test_pr2_review_round16",
    "test_pr2_review_round17",
    "test_pr2_review_round18",
    "test_pr2_review_round19",
    "test_pr2_review_round20",
    "test_pr2_review_round21",
    "test_pr2_review_round22",
    "test_pr2_review_round23",
    "test_pr2_review_round24",
    "test_pr2_review_round25",
    "test_pr2_review_round26",
    "test_pr2_review_round27",
    "test_pr2_review_round28",
    "test_pr2_review_round29",
    "test_pr2_review_round30",
    "test_pr2_review_round31",
)

PART1_MODULES = MODULES[:9]
PART2_MODULES = MODULES[9:16]
PART3_MODULES = MODULES[16:26]
PART4_MODULES = MODULES[26:36]
PART5_MODULES = MODULES[36:]


def main():
    ap = argparse.ArgumentParser(description="Run LDE gate suites.")
    ap.add_argument("--part", choices=("1", "2", "3", "4", "5", "all"), default="all")
    args = ap.parse_args()
    selected = (
        PART1_MODULES if args.part == "1"
        else PART2_MODULES if args.part == "2"
        else PART3_MODULES if args.part == "3"
        else PART4_MODULES if args.part == "4"
        else PART5_MODULES if args.part == "5"
        else MODULES
    )
    t0 = time.monotonic()
    warnings.simplefilter("error", ResourceWarning)
    loader = unittest.TestLoader()
    suite = unittest.TestSuite()
    for mod in selected:
        suite.addTests(loader.loadTestsFromName(mod))
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    dt = time.monotonic() - t0
    ok = result.wasSuccessful()
    tag = "ALL GATES" if args.part == "all" else f"PART {args.part} GATES"
    print(
        f"{tag} {'PASS' if ok else 'FAIL'}: "
        f"ran={result.testsRun} failures={len(result.failures)} "
        f"errors={len(result.errors)} skipped={len(result.skipped)} "
        f"elapsed={dt:.2f}s"
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
