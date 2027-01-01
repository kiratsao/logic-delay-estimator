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

    def test_02_a1a_note2_facade_mock_patch_and_delattr(self):
        from unittest import mock

        src_dir = os.path.join(ROOT, "src")
        if src_dir not in sys.path:
            sys.path.insert(0, src_dir)
        import ast_decl
        import ast_extract
        import cli
        import cli_support
        import const_eval
        import delay_calc
        import delay_w31

        orig_sig = delay_w31._W31_SIG
        with mock.patch.object(delay_calc, "_W31_SIG", 123):
            self.assertEqual(delay_calc._W31_SIG, 123)
            self.assertEqual(delay_w31._W31_SIG, 123)
        self.assertIs(delay_w31._W31_SIG, orig_sig)
        self.assertIs(delay_calc._W31_SIG, orig_sig)
        self.assertNotIn("_W31_SIG", delay_calc.__dict__)

        orig_dims = ast_decl._R3_ATOM_DIMS
        with mock.patch.object(ast_extract, "_R3_ATOM_DIMS", 456):
            self.assertEqual(ast_extract._R3_ATOM_DIMS, 456)
            self.assertEqual(ast_decl._R3_ATOM_DIMS, 456)
        self.assertIs(ast_decl._R3_ATOM_DIMS, orig_dims)
        self.assertIs(ast_extract._R3_ATOM_DIMS, orig_dims)
        self.assertNotIn("_R3_ATOM_DIMS", ast_extract.__dict__)

        orig_mock = cli_support._MOCK_FILE
        with mock.patch.object(cli, "_MOCK_FILE", 789):
            self.assertEqual(cli._MOCK_FILE, 789)
            self.assertEqual(cli_support._MOCK_FILE, 789)
        self.assertIs(cli_support._MOCK_FILE, orig_mock)
        self.assertIs(cli._MOCK_FILE, orig_mock)
        self.assertNotIn("_MOCK_FILE", cli.__dict__)

        orig_ceval = const_eval._W31_CEVAL_BIN
        with self.assertRaises(AttributeError):
            delattr(delay_calc, "_W31_CEVAL_BIN")
        self.assertIs(const_eval._W31_CEVAL_BIN, orig_ceval)


if __name__ == "__main__":
    unittest.main(verbosity=2)
