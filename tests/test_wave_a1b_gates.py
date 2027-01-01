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

    def test_03_part_s_services_protocol_runctx_and_hotspot_parity(self):
        import ast
        from unittest import mock

        src_dir = os.path.join(ROOT, "src")
        if src_dir not in sys.path:
            sys.path.insert(0, src_dir)
        import delay_calc
        import delay_memo
        import fo4_state

        hook_names = (
            "_is_parameter_name",
            "get_bit_width_from_elaborator",
            "_lazy_splice_for",
            "_inst_params_svc",
            "_inst_all_params_svc",
        )
        for hn in hook_names:
            self.assertNotIn(hn, delay_memo.__dict__, f"{hn} still bound on delay_memo")

        with open(os.path.join(src_dir, "delay_memo.py"), "r", encoding="utf-8") as fh:
            dm_tree = ast.parse(fh.read())
        set_fn = next(
            n for n in dm_tree.body if isinstance(n, ast.FunctionDef) and n.name == "set_elab_services"
        )
        self.assertEqual(
            [n for n in ast.walk(set_fn) if isinstance(n, ast.Global)],
            [],
            "set_elab_services must not use global rebinding",
        )
        with open(os.path.join(src_dir, "cli.py"), "r", encoding="utf-8") as fh:
            cli_tree = ast.parse(fh.read())
        cli_set_calls = [
            n.lineno
            for n in ast.walk(cli_tree)
            if isinstance(n, ast.Attribute) and n.attr == "set_elab_services"
        ]
        self.assertEqual(cli_set_calls, [], f"cli.py still calls set_elab_services at {cli_set_calls}")

        # Explicit RunCtx.services isolates custom services and restores _ACTIVE_SERVICES on exception.
        orig_compat_gbw = delay_memo._COMPAT_ELAB_SERVICES.get_bit_width_from_elaborator
        orig_active = delay_memo._ACTIVE_SERVICES[0]
        seen_active = []

        def _custom_gbw(_em, _nm):
            seen_active.append("gbw")
            raise RuntimeError("injected-svc-error")

        custom_svcs = delay_calc.ElabServices(
            is_parameter_name=lambda *_a, **_k: False,
            get_bit_width_from_elaborator=_custom_gbw,
            lazy_splice_for=lambda *_a, **_k: None,
        )
        gmap = {"top.a": {"kind": "IdentifierName", "identifier": {"text": "top.b"}}}
        ctx = delay_calc.RunCtx(gmap, {}, delay_calc.DepSet(), set(), {}, services=custom_svcs)
        fo4_state._TAINT_STACK.append([set(), set(), False, 0])
        try:
            with self.assertRaisesRegex(RuntimeError, "injected-svc-error"):
                delay_calc.calculate_tree_delay(
                    {"kind": "UnaryPrefixExpression", "operatorToken": {"text": "|"},
                     "operand": {"kind": "IdentifierName", "identifier": {"text": "top.a"}}},
                    ctx,
                )
        finally:
            fo4_state._TAINT_STACK.pop()
        self.assertEqual(seen_active, ["gbw"])
        self.assertIs(delay_memo._ACTIVE_SERVICES[0], orig_active)
        self.assertIs(delay_memo._COMPAT_ELAB_SERVICES.get_bit_width_from_elaborator, orig_compat_gbw)

        # Legacy save/assign/restore and mock.patch.object continue working on delay_calc.
        saved = (
            delay_calc._is_parameter_name,
            delay_calc.get_bit_width_from_elaborator,
            delay_calc._inst_params_svc,
        )
        try:
            fn_p = lambda *_a, **_k: True
            fn_w = lambda *_a, **_k: 13
            fn_ip = lambda *_a, **_k: {"W": 8}
            delay_calc._is_parameter_name = fn_p
            delay_calc.get_bit_width_from_elaborator = fn_w
            delay_calc._inst_params_svc = fn_ip
            self.assertIs(delay_calc._is_parameter_name, fn_p)
            self.assertIs(delay_calc.get_bit_width_from_elaborator, fn_w)
            self.assertIs(delay_calc._inst_params_svc, fn_ip)
            with mock.patch.object(delay_calc, "get_bit_width_from_elaborator", lambda *_a: 7):
                self.assertEqual(delay_calc.get_bit_width_from_elaborator({}, "x"), 7)
            self.assertIs(delay_calc.get_bit_width_from_elaborator, fn_w)
        finally:
            delay_calc._is_parameter_name, delay_calc.get_bit_width_from_elaborator, delay_calc._inst_params_svc = saved
        self.assertIs(delay_calc.get_bit_width_from_elaborator, saved[1])

        # --hotspot emits [HOTSPOT] labels for all wrapped targets.
        with tempfile.TemporaryDirectory(prefix="lde_a1b_hs_") as td:
            sv_path = os.path.join(td, "hs.sv")
            with open(sv_path, "w", encoding="ascii", newline="\n") as fh:
                fh.write(
                    "module top(input logic [7:0] a, b, input logic s, output logic [7:0] y);\n"
                    "  assign y = s ? (a + b) : (a ^ b);\n"
                    "endmodule\n"
                )
            proc = util.run_lde(["--top", "top", "--no-report", "--hotspot", "0.000000001", sv_path])
            self.assertEqual(proc.returncode, 0, (proc.stdout, proc.stderr))
            combined = proc.stdout + "\n" + proc.stderr
            self.assertIn("[HOTSPOT]", combined)


if __name__ == "__main__":
    unittest.main(verbosity=2)
