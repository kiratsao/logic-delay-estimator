#!/usr/bin/env python3
"""Regression suite for Wave A1b fixes and architectural invariants."""

import glob
import os
import subprocess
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

        # A1b-NOTE-3: del then reassign through facade preserves non-owner submodule bindings.
        import delay_walk

        orig_a_on = delay_calc._W31_A_ON
        try:
            del delay_calc._W31_A_ON
            self.assertFalse(hasattr(delay_calc, "_W31_A_ON"))
            delay_calc._W31_A_ON = orig_a_on
            self.assertIs(delay_calc._W31_A_ON, orig_a_on)
            self.assertIs(delay_w31._W31_A_ON, orig_a_on)
            self.assertIs(delay_walk._W31_A_ON, orig_a_on)
        finally:
            delay_calc._W31_A_ON = orig_a_on

    def test_03_part_s_services_protocol_runctx_and_hotspot_parity(self):
        import ast
        import contextlib
        import io
        import logging
        from unittest import mock

        src_dir = os.path.join(ROOT, "src")
        if src_dir not in sys.path:
            sys.path.insert(0, src_dir)
        import cli
        import delay_calc
        import delay_memo
        import fo4_state
        import hierarchy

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

        def _run_cli_inproc(argv):
            root_logger = logging.getLogger()
            orig_handlers = list(root_logger.handlers)
            orig_level = root_logger.level
            orig_argv = sys.argv
            out_buf = io.StringIO()
            err_buf = io.StringIO()
            rc = 0
            try:
                sys.argv = ["lde"] + list(argv)
                with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
                    try:
                        cli.main()
                    except SystemExit as exc:
                        rc = 0 if exc.code is None else exc.code
            finally:
                sys.argv = orig_argv
                for h in list(root_logger.handlers):
                    if h not in orig_handlers:
                        root_logger.removeHandler(h)
                        h.close()
                root_logger.setLevel(orig_level)
            self.assertEqual(rc, 0, (out_buf.getvalue(), err_buf.getvalue()))

        # A1b-KEEP-2 Repro 1 & Repro 2: CLI installs services onto the shared compat bundle.
        t05_path = os.path.join(ROOT, "tests", "rtl", "t05_packed_struct.sv")
        with tempfile.TemporaryDirectory(prefix="lde_a1b_k2_") as td:
            rpt1 = os.path.join(td, "r1.json")
            rpt2 = os.path.join(td, "r2.json")
            orig_ctd = cli.calculate_tree_delay
            orig_ipn = hierarchy._is_parameter_name
            hits = [0]
            wrapped_once = [False]

            def _stub_ipn(*args, **kwargs):
                hits[0] += 1
                return orig_ipn(*args, **kwargs)

            def _wrap_ctd(*args, **kwargs):
                if not wrapped_once[0]:
                    wrapped_once[0] = True
                    delay_calc._is_parameter_name = _stub_ipn
                return orig_ctd(*args, **kwargs)

            cli.calculate_tree_delay = _wrap_ctd
            try:
                _run_cli_inproc(["--top", "t05_packed_struct", "--no-report", "--format", "json", "-o", rpt1, t05_path])
            finally:
                cli.calculate_tree_delay = orig_ctd
                delay_calc._is_parameter_name = orig_ipn

            self.assertGreaterEqual(hits[0], 20, f"Expected stub hits during CLI run, got {hits[0]}")
            self.assertIs(delay_calc.get_bit_width_from_elaborator, hierarchy.get_bit_width_from_elaborator)
            self.assertIs(delay_calc._lazy_splice_for, hierarchy._lazy_splice_for)
            self.assertIs(delay_calc._inst_params_svc, hierarchy._inst_params)
            self.assertIs(delay_calc._inst_all_params_svc, hierarchy._inst_all_params)

            # Repro 2: spy on delay_calc.set_elab_services and call RunCtx without services= post-run.
            with mock.patch.object(delay_calc, "set_elab_services", wraps=delay_calc.set_elab_services) as spy:
                _run_cli_inproc(["--top", "t05_packed_struct", "--no-report", "--format", "json", "-o", rpt2, t05_path])
            self.assertEqual(spy.call_count, 1)

            post_ctx = delay_calc.RunCtx(gmap, {}, delay_calc.DepSet(), set(), {})
            fo4_state._TAINT_STACK.append([set(), set(), False, 0])
            try:
                delay_val = delay_calc.calculate_tree_delay(
                    {"kind": "UnaryPrefixExpression", "operatorToken": {"text": "|"},
                     "operand": {"kind": "IdentifierName", "identifier": {"text": "top.a"}}},
                    post_ctx,
                )
            finally:
                fo4_state._TAINT_STACK.pop()
            self.assertIsInstance(delay_val, tuple)
            self.assertIsInstance(delay_val[0], (int, float))

        # A1b-NOTE-8: catches routing legacy facade hook attrs to _COMPAT_ELAB_SERVICES instead of _ACTIVE_SERVICES[0].
        compat_ipn_before = delay_memo._COMPAT_ELAB_SERVICES.is_parameter_name
        fn_scoped = lambda *_a, **_k: False
        fn_override = lambda *_a, **_k: True
        scoped_svcs = delay_calc.ElabServices(
            is_parameter_name=fn_scoped,
            get_bit_width_from_elaborator=lambda *_a, **_k: 9,
            lazy_splice_for=lambda *_a, **_k: None,
        )
        self.assertIsNot(scoped_svcs, delay_memo._COMPAT_ELAB_SERVICES)
        with delay_memo._ServicesScope(scoped_svcs):
            self.assertIs(delay_calc._is_parameter_name, fn_scoped)
            self.assertIsNot(delay_calc._is_parameter_name, compat_ipn_before)
            delay_calc._is_parameter_name = fn_override
            self.assertIs(scoped_svcs.is_parameter_name, fn_override)
            self.assertIs(delay_memo._COMPAT_ELAB_SERVICES.is_parameter_name, compat_ipn_before)
        self.assertIs(delay_calc._is_parameter_name, delay_memo._COMPAT_ELAB_SERVICES.is_parameter_name)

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

    def test_04_part_r_registry_ownership_and_aba_parity(self):
        import ast
        import contextlib
        import importlib
        import io
        import logging
        import re

        src_dir = os.path.join(ROOT, "src")
        if src_dir not in sys.path:
            sys.path.insert(0, src_dir)
        import ast_loops
        import cli
        import cli_support
        import const_eval
        import delay_memo
        import delay_w31
        import fo4_state
        import hierarchy

        py_mods = sorted(f[:-3] for f in os.listdir(src_dir) if f.endswith(".py"))
        self.assertEqual(len(py_mods), 33)
        for mname in py_mods:
            importlib.import_module(mname)

        # 1. Exact coverage and zero unregistered mutable globals across all 33 modules.
        self.assertEqual(len(fo4_state.STATE_REGISTRY), 270)
        self.assertEqual(len(fo4_state.EXTERNAL_STATE_REGISTRY), 78)
        self.assertIn(("const_eval", "_SV_BUILTIN_WIDTHS"), fo4_state.EXTERNAL_STATE_REGISTRY)
        for mname in py_mods:
            mod = sys.modules[mname]
            mut = {
                n for n in dir(mod)
                if not n.startswith("__") and isinstance(getattr(mod, n), (dict, list, set))
            }
            if mname == "fo4_state":
                allowed = set(fo4_state.STATE_REGISTRY.keys()) | {"_OP_LABELS"}
                self.assertEqual(sorted(mut - allowed), [], "Unregistered fo4_state containers")
            else:
                reg = {n for mn, n in fo4_state.EXTERNAL_STATE_REGISTRY.keys() if mn == mname}
                self.assertEqual(sorted(mut - reg), [], f"Unregistered containers in {mname}")

        # A1b-NOTE-8: catches changing _BIG_MUX_LOGGED or any other container to preserve_across_runs.
        fo4_preserved = sorted(
            n for n, s in fo4_state.STATE_REGISTRY.items() if s.lifecycle == "preserve_across_runs"
        )
        ext_preserved = sorted(
            (m, n) for (m, n), s in fo4_state.EXTERNAL_STATE_REGISTRY.items() if s.lifecycle == "preserve_across_runs"
        )
        self.assertEqual(fo4_preserved, [])
        self.assertEqual(
            ext_preserved,
            [
                ("ast_decl", "_R3_ATOM_DIMS"),
                ("const_eval", "_SV_BUILTIN_WIDTHS"),
                ("const_eval", "_W31_CEVAL_BIN"),
                ("delay_scc_prep", "_AGG_SELFTEST_NOT_OUTSIDE"),
                ("delay_scc_prep", "_AGG_SELFTEST_OUTSIDE"),
                ("delay_scc_prep", "_AGG_SELFTEST_SIG"),
                ("delay_w31", "_W30_OPS"),
                ("hierarchy", "_DEEPFIND_BRANCH"),
            ],
        )

        # 2. Exact object identity with _REGISTRY and all 7 external aliases.
        fo4_state.reset_global_state()
        reg = fo4_state._REGISTRY
        for name in fo4_state.STATE_REGISTRY:
            self.assertIs(getattr(fo4_state, name), reg.get_object(name), name)
        for (mname, name) in fo4_state.EXTERNAL_STATE_REGISTRY:
            self.assertIs(getattr(sys.modules[mname], name), reg.get_external_object(mname, name), f"{mname}.{name}")
        alias_pairs = (
            (delay_memo, "_W27_LIVE", "_W27_LIVE"),
            (delay_memo, "_W27_UNWOUND", "_W27_UNWOUND"),
            (delay_memo, "_W27_COST", "_W27_COST"),
            (delay_memo, "_W30_XSPAN", "_W30_XSPAN_CACHE"),
            (delay_memo, "_W30_HW", "_W30_HW"),
            (delay_w31, "_W30_RR", "_W4_RHS_ROOT"),
            (delay_w31, "_W30_LHS", "_W4_LHS"),
        )
        for ext_mod, ext_name, fo4_name in alias_pairs:
            self.assertIs(getattr(ext_mod, ext_name), getattr(fo4_state, fo4_name), f"{ext_mod.__name__}.{ext_name}")

        # 3. Duplicate registration and invalid enum metadata fail closed.
        with self.assertRaises(ValueError):
            fo4_state.state_var("_W27", dict, "reset_per_run", "transient_scaffold", "delay_walk")
        with self.assertRaises(ValueError):
            fo4_state.external_state_var("const_eval", "_SV_BUILTIN_WIDTHS", dict, "preserve_across_runs", "shared_readonly", "frontend")
        with self.assertRaises(ValueError):
            fo4_state.state_var("_A1B_BAD_LC", dict, "bad_lifecycle", "worker_private", "frontend")
        with self.assertRaises(ValueError):
            fo4_state.external_state_var("fo4_state", "_A1B_BAD_ROLE", dict, "clear_per_run", "bad_role", "frontend")

        # 4. No cross-module top-level or runtime rebinding of registered fo4_state containers
        # (except lazy _W19_DECL_LEAVES cache in delay_width.py).
        reg_fo4 = set(fo4_state.STATE_REGISTRY)
        bad_rebinds = []
        for mname in py_mods:
            if mname == "fo4_state":
                continue
            path = os.path.join(src_dir, f"{mname}.py")
            with open(path, "r", encoding="ascii") as fh:
                tree = ast.parse(fh.read(), filename=path)
            for node in ast.walk(tree):
                if isinstance(node, ast.Assign):
                    for tgt in node.targets:
                        if (isinstance(tgt, ast.Attribute) and isinstance(tgt.value, ast.Name)
                                and tgt.value.id == "fo4_state" and tgt.attr in reg_fo4):
                            if not (mname == "delay_width" and tgt.attr == "_W19_DECL_LEAVES"):
                                bad_rebinds.append(f"{mname}.py:{node.lineno}: fo4_state.{tgt.attr}")
        self.assertEqual(bad_rebinds, [], f"Forbidden cross-module rebindings: {bad_rebinds}")

        # 5. Snapshot helper covering all 348 registered containers.
        def _snap_val(v):
            if isinstance(v, dict):
                return (
                    "dict",
                    tuple(sorted((repr(k), _snap_val(val)) for k, val in v.items())),
                )
            if isinstance(v, list):
                return ("list", tuple(_snap_val(x) for x in v))
            if isinstance(v, set):
                return ("set", tuple(sorted(_snap_val(x) for x in v)))
            if isinstance(v, tuple):
                return ("tuple", tuple(_snap_val(x) for x in v))
            if v is None or isinstance(v, (bool, int, float, str)):
                return ("atom", type(v).__name__, v)
            if hasattr(v, "hexdigest"):
                return ("hash", v.hexdigest())
            return ("obj", type(v).__name__)

        timing_slots = {
            ("fo4_state", "_PSIG_STATS"): (2,),
            ("fo4_state", "_NEXT_HEARTBEAT"): (0,),  # wall-clock epoch timestamp
            ("delay_w31", "_W31_R2_STAT"): (0,),
            ("delay_w31", "_W31_DOUT_STAT"): (0,),
        }
        len_only_keys = {
            ("fo4_state", "_BIT_WIDTH_CACHE"),
            ("fo4_state", "_SCAN_CACHE"),
            ("fo4_state", "_SCAN_BODY_INDEX"),
            ("fo4_state", "_ALL_WIDTH_BODIES_CACHE"),
            ("fo4_state", "_INST_ALL_PARAMS_CACHE"),
            ("fo4_state", "_NODE_WIDTH_CACHE"),
            ("fo4_state", "_NODE_NAME_WIDTH_CACHE"),
            ("fo4_state", "_NODE_CONST_CACHE"),
            ("fo4_state", "_NODE_MUX_CACHE"),
            ("fo4_state", "_NODE_PROBE_CACHE"),
            ("fo4_state", "_NODE_WIDE_SIG_CACHE"),
            ("fo4_state", "_NODE_SNIPPET_CACHE"),
            ("fo4_state", "_NODE_CANON_CACHE"),
            ("fo4_state", "_LSB0_VEC_CACHE"),
            ("fo4_state", "_FILL1_CACHE"),
            ("fo4_state", "_CAST_CACHE"),
            ("fo4_state", "_SIGNED_SYNTAX_CACHE"),
            ("fo4_state", "_MISS_LEAF_FIRST_CACHE"),
            ("fo4_state", "_PATH_PSIG_BODIES"),
            ("fo4_state", "_PSIG_WIDTH_BODIES"),
            ("fo4_state", "_PACKAGE_BODIES"),
            ("fo4_state", "_R3_ELABMAP"),
            ("fo4_state", "_R3_INSTMAP"),
            ("fo4_state", "_SITEFOLD_ALT_BODIES"),
            ("fo4_state", "_PARAM_REF_NODE_KEEPALIVE"),
            ("fo4_state", "_W4_RHS_ROOT"),
            ("fo4_state", "_W30_AGG_MEMOS"),
            ("fo4_state", "_W30_LINK_CACHE"),
            ("fo4_state", "_W30_CHAIN_CACHE"),
            ("delay_memo", "_M2_ENTRY_SITE"),
            ("delay_memo", "_M3_L"),
            ("delay_memo", "_M3_CL"),
            ("delay_memo", "_M3_KEYSIG"),
            ("delay_w31", "_W30_PI"),
            ("delay_w31", "_W30_RR"),
            ("delay_w31", "_W31_PM"),
            ("delay_w31", "_W31_SIG"),
            ("delay_w31", "_W31_SEEDIX"),
            ("delay_w31", "_W31_R2_WD"),
            ("delay_w31", "_W31_SG_REFS"),
            ("delay_w31", "_W31_SG_LEAF"),
            ("delay_w31", "_W31_SG_KR"),
            ("delay_w31", "_W31_SG_OV"),
            ("delay_w31", "_W31_DT"),
            ("delay_w31", "_W31_DLEAF"),
            ("delay_w31", "_W31_DOUT"),
            ("delay_w31", "_W31_DK"),
            ("delay_w31", "_W31_DREAD"),
            ("delay_w31", "_W31_PS_CHAIN"),
            ("delay_w31", "_W31B"),
            ("ast_loops", "_GEN_NOBLOCK_TREES"),
            ("hierarchy", "_DEEPFIND_BRANCH"),
            ("hierarchy", "_DEEPFIND_CENSUS"),
            ("cli_support", "_WALK_TAG"),
        }

        def _snap_all():
            snap = {}
            for name in fo4_state.STATE_REGISTRY:
                key = ("fo4_state", name)
                val = getattr(fo4_state, name)
                if key in len_only_keys:
                    snap[key] = ("len", len(val))
                elif key in timing_slots and isinstance(val, list):
                    idxs = timing_slots[key]
                    snap[key] = ("list", tuple(
                        ("timing",) if i in idxs else _snap_val(x)
                        for i, x in enumerate(val)
                    ))
                else:
                    snap[key] = _snap_val(val)
            for (mname, name) in fo4_state.EXTERNAL_STATE_REGISTRY:
                key = (mname, name)
                val = getattr(sys.modules[mname], name)
                if key in len_only_keys:
                    snap[key] = ("len", len(val))
                elif key in timing_slots and isinstance(val, list):
                    idxs = timing_slots[key]
                    snap[key] = ("list", tuple(
                        ("timing",) if i in idxs else _snap_val(x)
                        for i, x in enumerate(val)
                    ))
                else:
                    snap[key] = _snap_val(val)
            return snap

        # Verify reset_global_state() restores all clear_per_run/reset_per_run containers cleanly
        # while preserving hierarchy._DEEPFIND_BRANCH memo entries and zeroing _DEEPFIND_CENSUS counters.
        fo4_state.reset_global_state()
        clean_snap = _snap_all()

        def _dirty_container(obj):
            if isinstance(obj, dict):
                if not obj:
                    obj["__a1b_dirty__"] = 1
                else:
                    k0 = next(iter(obj))
                    v0 = obj[k0]
                    if isinstance(v0, bool):
                        obj[k0] = not v0
                    elif isinstance(v0, (int, float)):
                        obj[k0] = v0 + 777
                    elif isinstance(v0, (list, dict)):
                        _dirty_container(v0)
                    elif isinstance(v0, set):
                        v0.add("__a1b_dirty__")
                    else:
                        obj["__a1b_dirty__"] = 1
            elif isinstance(obj, set):
                obj.add("__a1b_dirty__")
            elif isinstance(obj, list):
                if not obj:
                    obj.append("__a1b_dirty__")
                else:
                    v0 = obj[0]
                    if isinstance(v0, bool):
                        obj[0] = not v0
                    elif isinstance(v0, (int, float)):
                        obj[0] = v0 + 7
                    elif v0 is None or isinstance(v0, str):
                        obj[0] = "__a1b_dirty__"
                    elif isinstance(v0, (list, dict)):
                        _dirty_container(v0)
                    else:
                        obj.append("__a1b_dirty__")

        skip_generic = set(fo4_state._REGISTRY._ext_aliases) | {
            ("cli_support", "_WALK_TRACE_FH"),
            ("cli_support", "_WALK_TRACE"),
            ("delay_memo", "_ACTIVE_SERVICES"),
            ("delay_memo", "_PERF2B_TERM"),
            ("hierarchy", "_DEEPFIND_CENSUS"),
            ("fo4_state", "_W19_DECL_LEAVES"),
        }
        class _DummyDF:
            pass

        dirtied_count = 0
        for name, spec in fo4_state.STATE_REGISTRY.items():
            key = ("fo4_state", name)
            if key in skip_generic or spec.lifecycle not in ("clear_per_run", "reset_per_run"):
                continue
            _dirty_container(getattr(fo4_state, name))
            dirtied_count += 1
        for (mname, name), spec in fo4_state.EXTERNAL_STATE_REGISTRY.items():
            key = (mname, name)
            if key in skip_generic or spec.lifecycle not in ("clear_per_run", "reset_per_run"):
                continue
            _dirty_container(getattr(sys.modules[mname], name))
            dirtied_count += 1
        self.assertGreater(dirtied_count, 250)

        fo4_state._W19_DECL_LEAVES = {"sig"}
        cli_support._WALK_TRACE.written = 9
        delay_memo._M3_COL["A"]["bogus"] = 1
        delay_memo._M3_STORE["A"][0] = 99
        delay_memo._PERF2B_TERM[0] = 3
        delay_memo._PERF2B_TERM[2].update(b"dirty")
        delay_memo._ACTIVE_SERVICES[0] = delay_memo.ElabServices()
        dummy_cell = [0, 11, 22]
        hierarchy._DEEPFIND_BRANCH[_DummyDF] = dummy_cell
        hierarchy._DEEPFIND_CENSUS[_DummyDF] = dummy_cell
        try:
            fo4_state.reset_global_state()
            # A1b-KEEP-1: memo entry persists while per-run counters are zeroed.
            self.assertIn(_DummyDF, hierarchy._DEEPFIND_BRANCH)
            self.assertIn(_DummyDF, hierarchy._DEEPFIND_CENSUS)
            self.assertEqual((dummy_cell[1], dummy_cell[2]), (0, 0))
            hierarchy._DEEPFIND_BRANCH.pop(_DummyDF, None)
            hierarchy._DEEPFIND_CENSUS.pop(_DummyDF, None)
            self.assertEqual(_snap_all(), clean_snap)
            self.assertIsNone(fo4_state._W19_DECL_LEAVES)
            self.assertEqual(cli_support._WALK_TRACE.written, 0)
            self.assertIn("A", delay_memo._M3_COL)
            self.assertNotIn("bogus", delay_memo._M3_COL["A"])
            self.assertEqual(delay_memo._M3_STORE["A"][0], 0)
            self.assertEqual(delay_memo._M2_CNT["id_entries"], 0)
            self.assertEqual(delay_memo._M3C["lookups"], 0)
            self.assertIs(delay_memo._ACTIVE_SERVICES[0], delay_memo._COMPAT_ELAB_SERVICES)
        finally:
            hierarchy._DEEPFIND_BRANCH.pop(_DummyDF, None)
            hierarchy._DEEPFIND_CENSUS.pop(_DummyDF, None)

        # A1b-KEEP-1 exact 3-run in-process regression: run 1 reads 5 live kinds, runs 2 & 3 read 0.
        t05_path = os.path.join(ROOT, "tests", "rtl", "t05_packed_struct.sv")
        df_script = (
            "import contextlib, io, json, logging, os, sys, tempfile\n"
            f"sys.path.insert(0, {src_dir!r})\n"
            "import cli\n"
            f"sv = {t05_path!r}\n"
            "lines = []\n"
            "with tempfile.TemporaryDirectory() as td:\n"
            "    for idx in range(3):\n"
            "        rpt = os.path.join(td, f'r{idx}.json')\n"
            "        rl = logging.getLogger(); oh = list(rl.handlers); ol = rl.level\n"
            "        ob, eb = io.StringIO(), io.StringIO()\n"
            "        sys.argv = ['lde', '--top', 't05_packed_struct', '--no-report', '--format', 'json', '-o', rpt, sv]\n"
            "        rc = 0\n"
            "        try:\n"
            "            with contextlib.redirect_stdout(ob), contextlib.redirect_stderr(eb):\n"
            "                try:\n"
            "                    cli.main()\n"
            "                except SystemExit as e:\n"
            "                    rc = 0 if e.code is None else e.code\n"
            "        finally:\n"
            "            for h in list(rl.handlers):\n"
            "                if h not in oh:\n"
            "                    rl.removeHandler(h); h.close()\n"
            "            rl.setLevel(ol)\n"
            "        assert rc == 0, (idx, rc, ob.getvalue(), eb.getvalue())\n"
            "        prof = [ln for ln in (ob.getvalue() + '\\n' + eb.getvalue()).splitlines() if '[PROFILE] Deep-find member types:' in ln]\n"
            "        assert len(prof) == 1, prof\n"
            "        lines.append(prof[0])\n"
            "print(json.dumps(lines))\n"
        )
        df_proc = subprocess.run(
            util.python_cmd("-c", df_script),
            cwd=ROOT,
            env=util.base_python_env(),
            capture_output=True,
            text=True,
        )
        self.assertEqual(df_proc.returncode, 0, (df_proc.stdout, df_proc.stderr))
        import json as _json
        df_lines = _json.loads(df_proc.stdout)
        self.assertIn("24 member(s) in 5 type(s), 5 live kind read(s)", df_lines[0])
        self.assertIn("24 member(s) in 5 type(s), 0 live kind read(s)", df_lines[1])
        self.assertIn("24 member(s) in 5 type(s), 0 live kind read(s)", df_lines[2])

        # 6. In-process A-B-A parity: default, --workers 2, and --cache (warm & cold-vs-warm).
        def _run_inproc(argv):
            root_logger = logging.getLogger()
            orig_handlers = list(root_logger.handlers)
            orig_level = root_logger.level
            orig_argv = sys.argv
            out_buf = io.StringIO()
            err_buf = io.StringIO()
            rc = 0
            try:
                sys.argv = ["lde"] + list(argv)
                with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
                    try:
                        cli.main()
                    except SystemExit as exc:
                        rc = 0 if exc.code is None else exc.code
            finally:
                sys.argv = orig_argv
                for h in list(root_logger.handlers):
                    if h not in orig_handlers:
                        root_logger.removeHandler(h)
                        h.close()
                root_logger.setLevel(orig_level)
            self.assertEqual(rc, 0, (out_buf.getvalue(), err_buf.getvalue()))
            return out_buf.getvalue(), err_buf.getvalue()

        def _norm_report(text):
            return re.sub(r"\d+\.\d+s\b", "<TIME>", text)

        def _diff_snaps(s1, s2):
            diffs = []
            for k in sorted(set(s1) | set(s2)):
                if s1.get(k) != s2.get(k):
                    diffs.append((k, s1.get(k), s2.get(k)))
            return diffs

        with tempfile.TemporaryDirectory(prefix="lde_a1b_aba_") as td:
            sv_a = os.path.join(td, "design_a.sv")
            sv_b = os.path.join(td, "design_b.sv")
            with open(sv_a, "w", encoding="ascii", newline="\n") as fh:
                fh.write(
                    "module top_a(\n"
                    "  input logic clk, input logic [7:0] a, b, input logic sel,\n"
                    "  output logic [7:0] y0, y1, y2, y3\n"
                    ");\n"
                    "  logic [7:0] n0, n1, n2, n3;\n"
                    "  assign n0 = sel ? (a + b) : (a ^ b);\n"
                    "  assign n1 = (a & b) | (n0 << 1);\n"
                    "  assign n2 = ~n1 + (sel ? a : b);\n"
                    "  assign n3 = n2 ^ (a + 8'h3);\n"
                    "  always_ff @(posedge clk) begin\n"
                    "    y0 <= n0; y1 <= n1; y2 <= n2; y3 <= n3;\n"
                    "  end\n"
                    "endmodule\n"
                )
            with open(sv_b, "w", encoding="ascii", newline="\n") as fh:
                fh.write(
                    "module top_b(\n"
                    "  input logic clk, input logic [3:0] x, y, input logic c,\n"
                    "  output logic [3:0] q0, q1, q2, q3\n"
                    ");\n"
                    "  logic [3:0] m0, m1, m2, m3;\n"
                    "  assign m0 = x ^ y;\n"
                    "  assign m1 = c ? (m0 + x) : (m0 - y);\n"
                    "  assign m2 = ~(m1 & x);\n"
                    "  assign m3 = m2 | (y + 4'h1);\n"
                    "  always_ff @(posedge clk) begin\n"
                    "    q0 <= m0; q1 <= m1; q2 <= m2; q3 <= m3;\n"
                    "  end\n"
                    "endmodule\n"
                )

            def _run_case(tag, top, sv, extra_args):
                rpt = os.path.join(td, f"{tag}.json")
                _run_inproc(["--top", top, "--format", "json", "-o", rpt, "--no-report"] + extra_args + [sv])
                with open(rpt, "r", encoding="ascii") as fh:
                    return _norm_report(fh.read()), _snap_all()

            # Mode 1: default A-B-A
            r_a1, s_a1 = _run_case("def_a1", "top_a", sv_a, [])
            _run_case("def_b", "top_b", sv_b, [])
            r_a3, s_a3 = _run_case("def_a3", "top_a", sv_a, [])
            self.assertEqual(r_a1, r_a3, "default A1 vs A3 report mismatch")
            self.assertEqual(_diff_snaps(s_a1, s_a3), [], "default A1 vs A3 state mismatch")

            # Mode 2: --workers 2 A-B-A
            w_a1, ws_a1 = _run_case("w2_a1", "top_a", sv_a, ["--workers", "2"])
            _run_case("w2_b", "top_b", sv_b, ["--workers", "2"])
            w_a3, ws_a3 = _run_case("w2_a3", "top_a", sv_a, ["--workers", "2"])
            self.assertEqual(w_a1, w_a3, "workers=2 A1 vs A3 report mismatch")
            self.assertEqual(_diff_snaps(ws_a1, ws_a3), [], "workers=2 A1 vs A3 state mismatch")

            # Mode 3a: --cache warm A-B-A (A0 seed -> A1 hit -> B miss/overwrite B file -> A3 hit A file)
            cfile_a = os.path.join(td, "cache_a.json")
            cfile_b = os.path.join(td, "cache_b.json")
            c_a0, _ = _run_case("cw_a0", "top_a", sv_a, ["--cache", cfile_a])
            c_a1, cs_a1 = _run_case("cw_a1", "top_a", sv_a, ["--cache", cfile_a])
            _run_case("cw_b", "top_b", sv_b, ["--cache", cfile_b])
            c_a3, cs_a3 = _run_case("cw_a3", "top_a", sv_a, ["--cache", cfile_a])
            self.assertEqual(c_a0, c_a1, "cache seed vs hit report mismatch")
            self.assertEqual(c_a1, c_a3, "cache warm A1 vs A3 report mismatch")
            self.assertEqual(_diff_snaps(cs_a1, cs_a3), [], "cache warm A1 vs A3 state mismatch")

            # Mode 3b: --cache cold-vs-warm (A1 cold -> B cold -> A3 warm hit)
            cfile_a2 = os.path.join(td, "cache_a2.json")
            cfile_b2 = os.path.join(td, "cache_b2.json")
            cw_a1, _ = _run_case("cc_a1", "top_a", sv_a, ["--cache", cfile_a2])
            _run_case("cc_b", "top_b", sv_b, ["--cache", cfile_b2])
            cw_a3, _ = _run_case("cc_a3", "top_a", sv_a, ["--cache", cfile_a2])
            self.assertEqual(cw_a1, cw_a3, "cache cold A1 vs warm A3 report mismatch")
            fo4_state.reset_global_state()
            # A1b-NOTE-7: _DEEPFIND_BRANCH/_DEEPFIND_CENSUS retain warmed types across runs,
            # so test_04 run alone starts cold and ends warm with zeroed per-run counters.
            preserved_df = {("hierarchy", "_DEEPFIND_BRANCH"), ("hierarchy", "_DEEPFIND_CENSUS")}
            post_diffs = [d for d in _diff_snaps(_snap_all(), clean_snap) if d[0] not in preserved_df]
            self.assertEqual(post_diffs, [], "post-cache reset mismatch")
            self.assertGreater(len(hierarchy._DEEPFIND_BRANCH), 0)
            self.assertTrue(all((c[1], c[2]) == (0, 0) for c in hierarchy._DEEPFIND_CENSUS.values()))

    def test_05_part_c_exception_safe_scopes_and_partial_enter_rollback(self):
        import ast
        from unittest import mock

        src_dir = os.path.join(ROOT, "src")
        if src_dir not in sys.path:
            sys.path.insert(0, src_dir)
        import ast_loops
        import ast_walk
        import fo4_state

        # 1. All 6 scope classes use __slots__ (no __dict__) and zero contextmanager decorators in fo4_state.py.
        scope_classes = (
            fo4_state.StackFrameScope,
            fo4_state.DepthScope,
            fo4_state.SetMemberScope,
            fo4_state.SlotValueScope,
            fo4_state.ListClearScope,
            fo4_state.CompositeScope,
        )
        for cls in scope_classes:
            self.assertTrue(hasattr(cls, "__slots__"), f"{cls.__name__} missing __slots__")
            inst = cls([]) if cls is fo4_state.ListClearScope else (
                cls() if cls is fo4_state.CompositeScope else cls([0], 1)
            )
            self.assertFalse(hasattr(inst, "__dict__"), f"{cls.__name__} has __dict__")

        fo4_path = os.path.join(src_dir, "fo4_state.py")
        with open(fo4_path, "r", encoding="ascii") as fh:
            fo4_tree = ast.parse(fh.read(), filename=fo4_path)
        for node in ast.walk(fo4_tree):
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                for dec in node.decorator_list:
                    dname = dec.attr if isinstance(dec, ast.Attribute) else getattr(dec, "id", "")
                    self.assertNotEqual(dname, "contextmanager", f"Forbidden @contextmanager on {node.name}")

        # 2. Normal exit, RuntimeError, and BaseException (_SignalTimeout/_GlobalTimeout) unwind cleanly.
        for exc_cls in (None, RuntimeError, fo4_state._SignalTimeout, fo4_state._GlobalTimeout):
            stk = ["base"]
            cell = [2]
            slot = ["orig"]
            s = {"pre"}
            lst = ["a", "b"]
            cm = fo4_state.CompositeScope(
                fo4_state.StackFrameScope(stk, "top"),
                fo4_state.DepthScope(cell, 3),
                fo4_state.SlotValueScope(slot, "new"),
                fo4_state.SetMemberScope(s, "tmp"),
                fo4_state.SetMemberScope(s, "pre"),
                fo4_state.ListClearScope(lst),
            )
            if exc_cls is None:
                with cm:
                    self.assertEqual(stk, ["base", "top"])
                    self.assertEqual(cell, [5])
                    self.assertEqual(slot, ["new"])
                    self.assertEqual(s, {"pre", "tmp"})
                    self.assertEqual(lst, [])
            else:
                with self.assertRaises(exc_cls):
                    with cm:
                        self.assertEqual(stk, ["base", "top"])
                        raise exc_cls("boom")
            self.assertEqual(stk, ["base"])
            self.assertEqual(cell, [2])
            self.assertEqual(slot, ["orig"])
            self.assertEqual(s, {"pre"})
            self.assertEqual(lst, ["a", "b"])

        # module_walk_scope restores all 8 slots on BaseException.
        fo4_state.reset_global_state()
        fo4_state._CUR_MODULE[0] = "m0"
        fo4_state._PSIG_CTX[0] = ("m0", "p0")
        fo4_state._PARAM_SYM_OUT[0] = ["ps"]
        fo4_state._FOLDED_READS_OUT[0] = {"fr"}
        fo4_state._OPT_WRITE_OUT[0] = {"ow"}
        fo4_state._OPTIONAL_WRITE_DEPTH[0] = 2
        fo4_state._COND_ELSE_DEPTH[0] = 1
        fo4_state._ENCL_TYPEDEF_STACK[:] = [("td", {})]
        with self.assertRaises(fo4_state._SignalTimeout):
            with fo4_state.module_walk_scope("m1", ("m1", "p1"), None, set(), set()):
                self.assertEqual(fo4_state._CUR_MODULE[0], "m1")
                self.assertEqual(fo4_state._ENCL_TYPEDEF_STACK, [])
                raise fo4_state._SignalTimeout()
        self.assertEqual(fo4_state._CUR_MODULE[0], "m0")
        self.assertEqual(fo4_state._PSIG_CTX[0], ("m0", "p0"))
        self.assertEqual(fo4_state._PARAM_SYM_OUT[0], ["ps"])
        self.assertEqual(fo4_state._FOLDED_READS_OUT[0], {"fr"})
        self.assertEqual(fo4_state._OPT_WRITE_OUT[0], {"ow"})
        self.assertEqual(fo4_state._OPTIONAL_WRITE_DEPTH[0], 2)
        self.assertEqual(fo4_state._COND_ELSE_DEPTH[0], 1)
        self.assertEqual(fo4_state._ENCL_TYPEDEF_STACK, [("td", {})])
        fo4_state.reset_global_state()

        # 3. CompositeScope partial-entry rollback in LIFO order + __exit__ exception resilience.
        for exc_cls in (RuntimeError, fo4_state._SignalTimeout):
            order = []
            depth = [0]
            stk = []

            class _RecScope:
                __slots__ = ("_tag", "_fail_exit")

                def __init__(self, tag, fail_exit=False):
                    self._tag = tag
                    self._fail_exit = fail_exit

                def __enter__(self):
                    order.append(f"enter:{self._tag}")
                    return self

                def __exit__(self, _t, _v, _tb):
                    order.append(f"exit:{self._tag}")
                    if self._fail_exit:
                        raise RuntimeError("exit-boom")
                    return False

            def _boom():
                raise exc_cls("mid-enter-fail")

            with self.assertRaises(exc_cls):
                with fo4_state.CompositeScope(
                    fo4_state.DepthScope(depth),
                    fo4_state.StackFrameScope(stk, "f"),
                    _RecScope("r0"),
                    _boom,
                    _RecScope("never"),
                ):
                    self.fail("body must not execute")
            self.assertEqual(depth, [0])
            self.assertEqual(stk, [])
            self.assertEqual(order, ["enter:r0", "exit:r0"])

            # Inner __exit__ raising must still unwind outer scopes.
            order2 = []

            class _Rec2:
                __slots__ = ("_tag", "_fail")

                def __init__(self, tag, fail=False):
                    self._tag = tag
                    self._fail = fail

                def __enter__(self):
                    order2.append(f"+{self._tag}")
                    return self

                def __exit__(self, _t, _v, _tb):
                    order2.append(f"-{self._tag}")
                    if self._fail:
                        raise RuntimeError("inner-exit-err")
                    return False

            with self.assertRaisesRegex(RuntimeError, "inner-exit-err"):
                with fo4_state.CompositeScope(_Rec2("outer"), _Rec2("inner", fail=True)):
                    pass
            self.assertEqual(order2, ["+outer", "+inner", "-inner", "-outer"])

        # 4. Live ast_walk partial-entry rollback when _analyze_loop_body_accum raises.
        import json
        import pyslang

        fo4_state.reset_global_state()
        tree = pyslang.syntax.SyntaxTree.fromText(
            "module m(input logic [3:0] a, output logic [3:0] y);\n"
            "  always_comb begin\n"
            "    for (int i = 0; i < 4; i = i + 1) y[i] = a[i];\n"
            "  end\n"
            "endmodule\n"
        )
        mod_json = json.loads(tree.root.to_json())
        with mock.patch.object(
            ast_loops,
            "_analyze_loop_body_accum",
            side_effect=RuntimeError("injected-accum-err"),
        ):
            with self.assertRaisesRegex(RuntimeError, "injected-accum-err"):
                ast_walk.walk_json_for_assignments(mod_json, {}, [], {}, {})
        self.assertEqual(fo4_state._LOOP_LOCAL_FRAMES, [])
        self.assertEqual(fo4_state._LOOP_ACC_FLAGS_STACK, [])
        self.assertEqual(fo4_state._LOOP_JUMP_STACK, [])
        self.assertEqual(fo4_state._FOR_LOOP_DEPTH, [0])

        # 5. Static AST check: zero manual push/pop/inc/dec remain in ast_walk.py on the 13 scope globals,
        # and zero empty CompositeScope() calls remain anywhere in ast_walk.py.
        scoped = {
            "_GEN_SCOPE_STACK", "_ENCL_TYPEDEF_STACK", "_LOOP_LOCAL_FRAMES",
            "_LOOP_JUMP_STACK", "_LOOP_ACC_FLAGS_STACK", "_PROC_DIRTY_KEYS_STACK",
            "_FOR_LOOP_DEPTH", "_PSIG_IN_LOOP", "_OPTIONAL_WRITE_DEPTH",
            "_COND_ELSE_DEPTH", "_WHILE_FB_DEPTH", "_W31_INJECTED", "_W31_SYM_BODIES",
        }
        aw_path = os.path.join(src_dir, "ast_walk.py")
        with open(aw_path, "r", encoding="ascii") as fh:
            aw_tree = ast.parse(fh.read(), filename=aw_path)
        leftovers = []
        empty_comp_calls = []
        for node in ast.walk(aw_tree):
            if (isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
                    and node.func.attr in ("append", "pop", "add", "discard")):
                val = node.func.value
                nm = val.attr if isinstance(val, ast.Attribute) else (val.id if isinstance(val, ast.Name) else None)
                if nm in scoped:
                    leftovers.append((node.lineno, nm, node.func.attr))
            elif isinstance(node, ast.AugAssign) and isinstance(node.target, ast.Subscript):
                val = node.target.value
                nm = val.attr if isinstance(val, ast.Attribute) else (val.id if isinstance(val, ast.Name) else None)
                if nm in scoped:
                    leftovers.append((node.lineno, nm, type(node.op).__name__))
            elif (isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
                    and node.func.attr == "CompositeScope" and not node.args and not node.keywords):
                empty_comp_calls.append(node.lineno)
        self.assertEqual(leftovers, [], f"Manual scope ops left in ast_walk.py: {leftovers}")
        self.assertEqual(empty_comp_calls, [], f"Empty CompositeScope() calls left in ast_walk.py: {empty_comp_calls}")

        # 5b. NOOP_SCOPE contract and zero per-statement/iteration CompositeScope allocation check.
        self.assertEqual(fo4_state.NOOP_SCOPE.__slots__, ())
        with fo4_state.NOOP_SCOPE as val:
            self.assertIsNone(val)
        self.assertIs(fo4_state.NOOP_SCOPE.__exit__(None, None, None), False)

        fo4_state.reset_global_state()
        stmts = "\n".join(f"    w[{k}] = a[{k % 4}] ^ b[{(k + 1) % 4}];" for k in range(32))
        gen_sv = (
            "module m_perf(input logic [3:0] a, b, output logic [31:0] w, "
            "output logic [15:0] y, g);\n"
            "  always_comb begin\n"
            f"{stmts}\n"
            "    for (int i = 0; i < 16; i = i + 1) y[i] = a[i % 4];\n"
            "  end\n"
            "  genvar gi;\n"
            "  generate\n"
            "    for (gi = 0; gi < 16; gi = gi + 1) begin : gen_b\n"
            "      assign g[gi] = b[gi % 4];\n"
            "    end\n"
            "  endgenerate\n"
            "endmodule\n"
        )
        perf_json = json.loads(pyslang.syntax.SyntaxTree.fromText(gen_sv).root.to_json())
        orig_comp = fo4_state.CompositeScope
        comp_count = [0]

        class _CountingCompositeScope(orig_comp):
            def __init__(self, *steps):
                comp_count[0] += 1
                super().__init__(*steps)

        with mock.patch.object(fo4_state, "CompositeScope", _CountingCompositeScope):
            ast_walk.walk_json_for_assignments(perf_json, {}, [], {}, {})
        self.assertLessEqual(
            comp_count[0], 2,
            f"Expected <= 2 CompositeScope allocations, got {comp_count[0]}",
        )

        # 5c. A1b-NOTE-4: verify DepthScope(_COND_ELSE_DEPTH) and _PROC_DIRTY_KEYS_STACK parent merge.
        import ast_subst

        cond_sv = (
            "module m_cond(input logic s, a, b, output logic y);\n"
            "  always_comb begin\n"
            "    if (s) y = a;\n"
            "    else y = b;\n"
            "  end\n"
            "endmodule\n"
        )
        cond_json = json.loads(pyslang.syntax.SyntaxTree.fromText(cond_sv).root.to_json())
        depths = []
        orig_reg = ast_subst.register_assignment

        def _rec_reg(*args, **kwargs):
            depths.append(fo4_state._COND_ELSE_DEPTH[0])
            return orig_reg(*args, **kwargs)

        fo4_state.reset_global_state()
        with mock.patch.object(ast_subst, "register_assignment", _rec_reg):
            ast_walk.walk_json_for_assignments(cond_json, {}, [], {}, {})
        self.assertIn(0, depths, f"Expected then-arm depth 0 in {depths}")
        self.assertIn(1, depths, f"Expected else-arm depth 1 in {depths}")
        self.assertEqual(fo4_state._COND_ELSE_DEPTH, [0])

        dirty_sv = (
            "module m_dirty(input logic a, b, c, output logic y);\n"
            "  logic t;\n"
            "  always_comb begin\n"
            "    t = a;\n"
            "    if (t) y = b;\n"
            "    else y = c;\n"
            "    t = b;\n"
            "  end\n"
            "endmodule\n"
        )
        dirty_json = json.loads(pyslang.syntax.SyntaxTree.fromText(dirty_sv).root.to_json())
        parent_dirty = set()
        fo4_state.reset_global_state()
        with fo4_state.StackFrameScope(fo4_state._PROC_DIRTY_KEYS_STACK, parent_dirty):
            ast_walk.walk_json_for_assignments(dirty_json, {}, [], {}, {})
        self.assertTrue({"t", "y"}.issubset(parent_dirty), f"Expected {{'t','y'}} merged, got {parent_dirty}")
        self.assertEqual(fo4_state._PROC_DIRTY_KEYS_STACK, [])

        # 6. Registry and shard-capturable invariants stay untouched (ignoring delay_width's _OP_LABELS constant if loaded).
        self.assertEqual(len(fo4_state.STATE_REGISTRY), 270)
        self.assertEqual(len(set(fo4_state._shard_capturable()) - {"_OP_LABELS"}), 167)


if __name__ == "__main__":
    unittest.main(verbosity=2)
