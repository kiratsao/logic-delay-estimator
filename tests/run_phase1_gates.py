#!/usr/bin/env python3
"""Unified Phase 1 gate runner (architecture, golden equivalence, determinism)."""

import os
import sys
import time
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TESTS_DIR = os.path.join(ROOT, "tests")
if TESTS_DIR not in sys.path:
    sys.path.insert(0, TESTS_DIR)

MODULES = (
    "test_architecture_gates",
    "test_golden_equivalence",
    "test_determinism",
)


def main():
    t0 = time.monotonic()
    loader = unittest.TestLoader()
    suite = unittest.TestSuite()
    for name in MODULES:
        suite.addTests(loader.loadTestsFromName(name))
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    elapsed = time.monotonic() - t0
    status = "PASS" if result.wasSuccessful() else "FAIL"
    print(
        f"\nPHASE 1 GATES {status}: ran={result.testsRun} "
        f"failures={len(result.failures)} errors={len(result.errors)} "
        f"elapsed={elapsed:.2f}s"
    )
    sys.exit(0 if result.wasSuccessful() else 1)


if __name__ == "__main__":
    main()
