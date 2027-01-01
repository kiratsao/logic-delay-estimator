#!/usr/bin/env python3
"""Regression suite for Wave A1b fixes and architectural invariants."""

import glob
import os
import sys
import tempfile
import unittest

TESTS_DIR = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(TESTS_DIR)
if TESTS_DIR not in sys.path:
    sys.path.insert(0, TESTS_DIR)

import _lde_test_util as util  # noqa: E402


class WaveA1bGatesTest(unittest.TestCase):
    def test_01_a1a_note5_hierarchy_dump_knobs_import_os(self):
        with tempfile.TemporaryDirectory(prefix="lde_a1b_note5_") as td:
            trace_path = os.path.join(td, "df_trace")
            proc = util.run_lde(["--version"], extra_env={"LDE_DEEPFIND_TRACE": trace_path})
            self.assertEqual(proc.returncode, 0, (proc.stdout, proc.stderr))
            self.assertNotIn("NameError", proc.stderr)
            self.assertEqual(len(glob.glob(trace_path + ".*")), 1, proc.stderr)

            psig_path = os.path.join(td, "psig_dump")
            proc = util.run_lde(["--version"], extra_env={"LDE_PSIG_BODIES_DUMP": psig_path})
            self.assertEqual(proc.returncode, 0, (proc.stdout, proc.stderr))
            self.assertNotIn("NameError", proc.stderr)
            self.assertEqual(len(glob.glob(psig_path + ".*")), 1, proc.stderr)

            sv_path = os.path.join(td, "tiny.sv")
            with open(sv_path, "w", encoding="ascii", newline="\n") as fh:
                fh.write("module top(input logic a, output logic y);\n  assign y = ~a;\nendmodule\n")
            trace2 = os.path.join(td, "df_trace2")
            psig2 = os.path.join(td, "psig_dump2")
            proc = util.run_lde(
                ["--top", "top", "--no-report", sv_path],
                extra_env={"LDE_DEEPFIND_TRACE": trace2, "LDE_PSIG_BODIES_DUMP": psig2},
            )
            self.assertEqual(proc.returncode, 0, (proc.stdout, proc.stderr))
            self.assertNotIn("NameError", proc.stderr)
            self.assertEqual(len(glob.glob(trace2 + ".*")), 1, proc.stderr)
            self.assertEqual(len(glob.glob(psig2 + ".*")), 1, proc.stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
