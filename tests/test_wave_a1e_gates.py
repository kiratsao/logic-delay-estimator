#!/usr/bin/env python3
"""Wave A1e regression gates: IR canonical keys, shard codec, services, facades, and test infra."""

import json
import os
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
TESTS = os.path.dirname(os.path.abspath(__file__))
if SRC not in sys.path:
    sys.path.insert(0, SRC)
if TESTS not in sys.path:
    sys.path.insert(0, TESTS)

import _lde_test_util as util  # noqa: E402
import run_all_gates as rag  # noqa: E402


def _ident(name):
    return {"kind": "IdentifierName", "identifier": {"text": name}}


class WaveA1eGatesTest(unittest.TestCase):
    def test_01_canonical_semantic_key_dag_allowlist_tokens_numeric_hashability(self):
        import synth_ir

        def _make_diamond(depth):
            cur = _ident("leaf")
            for _ in range(depth):
                cur = {
                    "kind": "AddExpression",
                    "left": cur,
                    "right": cur,
                }
            return cur

        d1 = _make_diamond(25)
        d2 = _make_diamond(25)
        # Warm import/code path once.
        self.assertIsNotNone(synth_ir.canonical_semantic_key(_make_diamond(3)))
        t0 = time.perf_counter()
        k1 = synth_ir.canonical_semantic_key(d1)
        dt = time.perf_counter() - t0
        k2 = synth_ir.canonical_semantic_key(d2)
        self.assertIsNotNone(k1)
        self.assertEqual(k1, k2)
        self.assertEqual(hash(k1), hash(k2))
        self.assertLess(dt, 0.020, f"depth-25 shared diamond took {dt:.4f}s (expected < 0.020s)")

        # Depth-1200 linear chain must not hit RecursionError.
        chain = _ident("x0")
        for i in range(1200):
            chain = {"kind": "ParenthesizedExpression", "expression": chain}
        kc = synth_ir.canonical_semantic_key(chain)
        self.assertIsNotNone(kc)
        self.assertIsInstance(hash(kc), int)

        # Fail closed on all 12 listed flags plus any unknown __* key.
        base = synth_ir.PortCrossing(
            provenance=synth_ir.Provenance.PORT_INPUT,
            port_name="p",
            expr=_ident("a"),
        )
        all_flags = (
            "__opt_implicit_hold",
            "__opt_hold_parent",
            "__tainted",
            "__incomplete",
            "__dyn_tail",
            "__partial",
            "__w31lp",
            "__capped",
            "__uninit_decl",
            "__w31um",
            "__reassigned_select",
            "__multi_write",
            "__custom_unknown_flag",
        )
        for flag in all_flags:
            bad = dict(base.to_dict(recursive=True))
            bad[flag] = True
            self.assertIsNone(synth_ir.canonical_semantic_key(bad), f"did not reject {flag}")

        # Allowlisted semantic metadata alters key; ignorable metadata does not.
        k_base = synth_ir.canonical_semantic_key(base)
        d_sem = base.to_dict(recursive=True)
        d_sem["__decl_width"] = 8
        k_sem = synth_ir.canonical_semantic_key(d_sem)
        self.assertIsNotNone(k_sem)
        self.assertNotEqual(k_base, k_sem)
        d_ign = base.to_dict(recursive=True)
        d_ign["__trace_key"] = "tk1"
        d_ign["__snap_frozen"] = True
        self.assertEqual(k_base, synth_ir.canonical_semantic_key(d_ign))

        # Token shortcut allowlist vs unsupported kind vs supported ArtificialTag parity.
        bad_tok_parent = {
            "kind": "IdentifierName",
            "identifier": {"kind": "UnsupportedSyntax", "text": "x"},
        }
        self.assertIsNone(synth_ir.canonical_semantic_key(bad_tok_parent))
        good_tok1 = {
            "kind": "IdentifierName",
            "identifier": {"kind": "Identifier", "text": "a", "trivia": []},
        }
        good_tok2 = {
            "kind": "IdentifierName",
            "identifier": {"kind": "Identifier", "text": "a"},
        }
        self.assertEqual(
            synth_ir.canonical_semantic_key(good_tok1),
            synth_ir.canonical_semantic_key(good_tok2),
        )
        no_kind_tok = {"kind": "IdentifierName", "identifier": {"text": "a"}}
        self.assertIsNotNone(synth_ir.canonical_semantic_key(no_kind_tok))

        tag_node = synth_ir.ArtificialTag(text="t")
        tag_dict = {"kind": "ArtificialTag", "text": "t"}
        wrap_node = synth_ir.PortCrossing(port_name="p", expr=tag_node)
        wrap_dict = synth_ir.PortCrossing(port_name="p", expr=tag_dict)
        self.assertEqual(
            synth_ir.canonical_semantic_key(wrap_node),
            synth_ir.canonical_semantic_key(wrap_dict),
        )

        # Numeric (-0.0 -> 0.0, NaN -> None) and hashability checks.
        n_pos = {"kind": "RealLiteralExpression", "literal": 0.0}
        n_neg = {"kind": "RealLiteralExpression", "literal": -0.0}
        n_nan = {"kind": "RealLiteralExpression", "literal": float("nan")}
        self.assertEqual(
            synth_ir.canonical_semantic_key(n_pos),
            synth_ir.canonical_semantic_key(n_neg),
        )
        self.assertIsNone(synth_ir.canonical_semantic_key(n_nan))
        self.assertEqual(
            synth_ir.canonical_semantic_key(base, scope=0.0, bit_coords=(0.0,), type_coercion=0.0),
            synth_ir.canonical_semantic_key(base, scope=-0.0, bit_coords=(-0.0,), type_coercion=-0.0),
        )
        self.assertIsNone(synth_ir.canonical_semantic_key(base, scope=float("nan")))
        self.assertIsNone(synth_ir.canonical_semantic_key(base, bit_coords=(float("nan"),)))
        self.assertIsNone(synth_ir.canonical_semantic_key(base, type_coercion=float("nan")))
        for bad_arg in ([1], {"a": 1}, (1, [2])):
            self.assertIsNone(synth_ir.canonical_semantic_key(base, scope=bad_arg))
            self.assertIsNone(synth_ir.canonical_semantic_key(base, bit_coords=bad_arg))
            self.assertIsNone(synth_ir.canonical_semantic_key(base, type_coercion=bad_arg))

        # Non-string dict keys and cycle in InlinedStructReturn.fields fail closed.
        self.assertIsNone(synth_ir.canonical_semantic_key({"kind": "IdentifierName", 1: "x"}))
        isr_non_str = synth_ir.InlinedStructReturn(base="s", fields={1: _ident("a")})
        self.assertIsNone(synth_ir.canonical_semantic_key(isr_non_str))
        isr_cyc = synth_ir.InlinedStructReturn(base="s", fields={})
        isr_cyc.fields["self"] = isr_cyc
        self.assertIsNone(synth_ir.canonical_semantic_key(isr_cyc))

    def test_02_deep_nested_rename_and_copy_kind(self):
        import synth_ir

        inner_dict = _ident("d0")
        inner_node = synth_ir.PortCrossing(port_name="p", expr=_ident("n0"))
        nested = [(_ident("t0"), [inner_dict, inner_node])]
        isr = synth_ir.InlinedStructReturn(
            provenance=synth_ir.Provenance.FN_STRUCT_RETURN,
            base="b",
            fields={"f": nested},
        )

        def _ren(node):
            if isinstance(node, synth_ir.SynthNode):
                return node.rename(_ren)
            if node.get("kind") == "IdentifierName":
                return _ident("p." + node["identifier"]["text"])
            return node

        isr_ren = isr.rename(_ren)
        self.assertIsInstance(isr_ren, synth_ir.InlinedStructReturn)
        self.assertEqual(isr.fields["f"][0][0]["identifier"]["text"], "t0")
        self.assertEqual(isr.fields["f"][0][1][0]["identifier"]["text"], "d0")
        self.assertIs(isr.fields["f"][0][1][1], inner_node)
        self.assertEqual(isr.fields["f"][0][1][1].expr["identifier"]["text"], "n0")
        f_ren = isr_ren.fields["f"]
        self.assertIsInstance(f_ren, list)
        self.assertIsInstance(f_ren[0], tuple)
        self.assertEqual(f_ren[0][0]["identifier"]["text"], "p.t0")
        self.assertEqual(f_ren[0][1][0]["identifier"]["text"], "p.d0")
        self.assertEqual(f_ren[0][1][1].expr["identifier"]["text"], "p.n0")

        # List slot containing nested tuple/list of dicts and nodes.
        mux = synth_ir.ArtificialMux(
            provenance=synth_ir.Provenance.COND_BRANCH,
            branches=[(_ident("b0"), [_ident("b1")])],
            selects=[],
        )
        mux_ren = mux.rename(_ren)
        self.assertEqual(mux_ren.branches[0][0]["identifier"]["text"], "p.b0")
        self.assertEqual(mux_ren.branches[0][1][0]["identifier"]["text"], "p.b1")
        self.assertEqual(mux.branches[0][0]["identifier"]["text"], "b0")

        # copy(kind=node.kind) succeeds; mismatched kind raises KeyError.
        dup = mux.copy(kind=mux.kind)
        self.assertIsInstance(dup, synth_ir.ArtificialMux)
        self.assertIs(dup.provenance, synth_ir.Provenance.COND_BRANCH)
        self.assertEqual(dup.branches[0][0]["identifier"]["text"], "b0")
        with self.assertRaises(KeyError):
            mux.copy(kind="PortCrossing")

    def test_03_injective_shard_codec(self):
        import fo4_state
        import synth_ir

        cases = [
            {"__synth__": 1},
            {"__tk__": 1},
            {"__t__": 1},
            {"__s__": 1},
            {"__s__": [1], "__frozen__": True},
            {"__s__": [1], "__frozen__": False},
            {"outer": [{"__synth__": ["PortCrossing", "unknown", {}]}, {"__t__": [1, 2]}]},
        ]
        for obj in cases:
            enc = fo4_state._shard_enc(obj)
            dec = fo4_state._shard_dec(json.loads(json.dumps(enc)))
            self.assertIs(type(dec), dict, (obj, dec))
            self.assertEqual(dec, obj, (obj, enc, dec))

        real_node = synth_ir.ArtificialTag(provenance=synth_ir.Provenance.SYNTH_TAG, text="ok")
        real_tuple = (1, "two")
        real_set = {1, 2}
        real_fset = frozenset({3, 4})
        for val, expected_type in (
            (real_node, synth_ir.ArtificialTag),
            (real_tuple, tuple),
            (real_set, set),
            (real_fset, frozenset),
        ):
            enc = fo4_state._shard_enc(val)
            dec = fo4_state._shard_dec(json.loads(json.dumps(enc)))
            self.assertIs(type(dec), expected_type, (val, dec))
            if expected_type is synth_ir.ArtificialTag:
                self.assertEqual(dec.text, "ok")
                self.assertIs(dec.provenance, synth_ir.Provenance.SYNTH_TAG)
            else:
                self.assertEqual(dec, val)

        # A1d-NOTE-3: same-type dict/list/tuple subclasses holding equal SynthNodes.
        class _DictSub(dict):
            pass

        class _ListSub(list):
            pass

        class _TupleSub(tuple):
            pass

        t_a = synth_ir.ArtificialTag(provenance=synth_ir.Provenance.SYNTH_TAG, text="eq")
        t_b = synth_ir.ArtificialTag(provenance=synth_ir.Provenance.SYNTH_TAG, text="eq")
        self.assertIsNot(t_a, t_b)
        self.assertTrue(fo4_state._shard_values_equal(_DictSub(k=t_a), _DictSub(k=t_b)))
        self.assertTrue(fo4_state._shard_values_equal(_ListSub([t_a]), _ListSub([t_b])))
        self.assertTrue(fo4_state._shard_values_equal(_TupleSub((t_a,)), _TupleSub((t_b,))))
        t_c = synth_ir.ArtificialTag(provenance=synth_ir.Provenance.SYNTH_TAG, text="ne")
        self.assertFalse(fo4_state._shard_values_equal(_DictSub(k=t_a), _DictSub(k=t_c)))
        self.assertFalse(fo4_state._shard_values_equal(_ListSub([t_a]), _ListSub([t_c])))
        self.assertFalse(fo4_state._shard_values_equal(_TupleSub((t_a,)), _TupleSub((t_c,))))

    def test_04_service_locator_removal_and_hotspot_scoping(self):
        import ast_extract
        import cli
        import delay_calc
        import delay_memo
        import fo4_state
        import hierarchy
        import utils

        self.assertFalse(hasattr(delay_memo, "_COMPAT_ELAB_SERVICES"))
        self.assertFalse(hasattr(delay_memo, "set_elab_services"))
        self.assertFalse(hasattr(delay_calc, "set_elab_services"))
        self.assertFalse(hasattr(delay_calc, "_LEGACY_SVC_ATTRS"))

        with self.assertRaises(TypeError):
            delay_memo.RunCtx({}, {}, delay_memo.DepSet(), set(), {})

        sentinel = delay_memo.ElabServices(
            is_parameter_name=lambda *_a, **_kw: True,
            get_bit_width_from_elaborator=lambda *_a, **_kw: 99,
        )
        with delay_calc.ServicesScope(sentinel):
            self.assertIs(delay_memo._ACTIVE_SERVICES[0], sentinel)
        self.assertIsNot(delay_memo._ACTIVE_SERVICES[0], sentinel)

        fo4_state.reset_global_state()
        fresh_svcs = delay_memo.ElabServices(
            is_parameter_name=hierarchy.is_parameter_name,
            get_bit_width_from_elaborator=hierarchy.get_bit_width_from_elaborator,
        )
        ctx = delay_memo.RunCtx({}, {}, delay_memo.DepSet(), set(), {}, services=fresh_svcs)
        self.assertIs(ctx.services, fresh_svcs)
        self.assertIsNot(ctx.services, sentinel)
        self.assertIsNot(delay_memo._ACTIVE_SERVICES[0], sentinel)

        orig_refs = (
            utils.extract_signals,
            ast_extract.extract_signals,
            delay_calc._node_width,
            delay_calc._node_is_const_subtree,
            delay_calc._operand_snippet,
            delay_calc.extract_signals,
            hierarchy._is_parameter_name,
            hierarchy.get_bit_width_from_elaborator,
            hierarchy.extract_signals,
        )
        for _ in range(2):
            with cli._build_hotspot_scope(threshold=1.0):
                self.assertIsNot(utils.extract_signals, orig_refs[0])
                self.assertIsNot(delay_calc._node_width, orig_refs[2])
            after_refs = (
                utils.extract_signals,
                ast_extract.extract_signals,
                delay_calc._node_width,
                delay_calc._node_is_const_subtree,
                delay_calc._operand_snippet,
                delay_calc.extract_signals,
                hierarchy._is_parameter_name,
                hierarchy.get_bit_width_from_elaborator,
                hierarchy.extract_signals,
            )
            for orig, after in zip(orig_refs, after_refs):
                self.assertIs(after, orig)

    def test_05_strict_facade_setattr(self):
        import ast_extract
        import cli
        import delay_calc
        import fo4_state

        for mod in (delay_calc, ast_extract, cli):
            with self.assertRaises(AttributeError):
                setattr(mod, "_nonexistent_a1e_test_attr", 1)

        orig_fn = delay_calc._node_width
        sentinel = object()
        with fo4_state.FacadeAttrScope(delay_calc, (("_node_width", sentinel),)):
            self.assertIs(delay_calc._node_width, sentinel)
        self.assertIs(delay_calc._node_width, orig_fn)

        with self.assertRaises(AttributeError):
            with fo4_state.FacadeAttrScope(
                delay_calc,
                (("_node_width", sentinel), ("_nonexistent_a1e_unwind_attr", 1)),
            ):
                pass
        self.assertIs(delay_calc._node_width, orig_fn)

    @unittest.skipUnless(os.name == "posix", "POSIX process-group semantics")
    def test_06_timeout_kills_orphaned_pipe_grandchild(self):
        with tempfile.TemporaryDirectory(prefix="ldea1e_pg_") as td:
            pid_file = os.path.join(td, "gc.pid")
            script = (
                "import os, signal, subprocess, sys, time\n"
                "gc = subprocess.Popen(\n"
                "    [sys.executable, '-c',\n"
                "     'import os, signal, time; '\n"
                "     'signal.signal(signal.SIGTERM, signal.SIG_IGN); '\n"
                "     'open(os.environ[\"GC_PID_FILE\"], \"w\").write(str(os.getpid())); '\n"
                "     'time.sleep(60)'],\n"
                "    env={**os.environ, 'GC_PID_FILE': sys.argv[1]},\n"
                "    stdout=None, stderr=None,\n"
                ")\n"
                "time.sleep(60)\n"
            )
            proc = subprocess.Popen(
                [sys.executable, "-c", script, pid_file],
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                start_new_session=True,
            )
            deadline = time.monotonic() + 5.0
            while not os.path.exists(pid_file) and time.monotonic() < deadline:
                time.sleep(0.05)
            self.assertTrue(os.path.exists(pid_file), "grandchild did not write pid file")
            with open(pid_file, "r", encoding="utf-8") as fh:
                gc_pid = int(fh.read().strip())

            t0 = time.monotonic()
            rag._terminate_proc_group(proc, term_grace_s=0.3)
            try:
                proc.communicate(timeout=5.0)
            except subprocess.TimeoutExpired:
                for pipe in (proc.stdout, proc.stderr):
                    if pipe is not None:
                        pipe.close()
                self.fail("communicate hung after _terminate_proc_group")
            dt = time.monotonic() - t0
            self.assertLess(dt, 5.0, f"cleanup took {dt:.2f}s")
            with self.assertRaises(ProcessLookupError):
                os.kill(gc_pid, 0)

    def test_07_pythonwarnings_overrides_ignore_resource_warning(self):
        saved = os.environ.get("PYTHONWARNINGS")
        try:
            for inherited in ("ignore::ResourceWarning", "ignore"):
                os.environ["PYTHONWARNINGS"] = inherited
                for fn in (util.base_python_env, util._base_fresh_bytecode_env):
                    env = fn(extra_env={"PYTHONWARNINGS": "ignore::ResourceWarning"})
                    pw = env["PYTHONWARNINGS"]
                    self.assertTrue(pw.endswith(util.RESOURCE_WARNING_FILTER), pw)
                    proc = subprocess.run(
                        [sys.executable, "-B", "-c", "import warnings; warnings.warn('x', ResourceWarning)"],
                        env=env,
                        capture_output=True,
                        text=True,
                        timeout=15,
                    )
                    self.assertNotEqual(proc.returncode, 0, (inherited, fn.__name__, proc.stderr))
        finally:
            if saved is None:
                os.environ.pop("PYTHONWARNINGS", None)
            else:
                os.environ["PYTHONWARNINGS"] = saved

    def test_08_verilator_stale_nonexec_cache_replacement_jobs_and_zygote_timeout(self):
        with tempfile.TemporaryDirectory(prefix="ldea1e_veril_") as td:
            fake_bin = os.path.join(td, "fake_verilator")
            cache_dir = os.path.join(td, "cache")
            os.makedirs(cache_dir, exist_ok=True)
            util.write_file(
                fake_bin,
                "#!/usr/bin/env python3\n"
                "import os, sys\n"
                "if '--version' in sys.argv:\n"
                "    print('Verilator 5.0-fake')\n"
                "    raise SystemExit(0)\n"
                "mdir = sys.argv[sys.argv.index('--Mdir') + 1]\n"
                "os.makedirs(mdir, exist_ok=True)\n"
                "exe = os.path.join(mdir, 'Vtop')\n"
                "with open(exe, 'w', encoding='utf-8') as fh:\n"
                "    fh.write('#!/usr/bin/env python3\\nprint(\"SIM_OK\")\\n')\n"
                "os.chmod(exe, 0o755)\n",
            )
            os.chmod(fake_bin, 0o755)

            sv = "module top; endmodule\n"
            tb = "int main(){return 0;}\n"
            flags = []
            saved_env = os.environ.copy()
            try:
                os.environ[util.VERILATOR_CACHE_ENV] = cache_dir
                os.environ.pop(util.VERILATOR_NO_CACHE_ENV, None)
                ver = util.verilator_version_string(fake_bin)
                key = util._verilator_cache_key(ver, "top", sv.encode("utf-8"), tb.encode("utf-8"), flags)
                final_exe = os.path.join(cache_dir, f"{key}_Vtop")
                util.write_file(final_exe, "CORRUPT")
                os.chmod(final_exe, 0o644)

                build1, sim1 = util.run_verilator_cached(sv, "top", tb, flags, verilator_bin=fake_bin)
                self.assertIsNotNone(build1)
                self.assertEqual(build1.returncode, 0)
                self.assertTrue(os.access(final_exe, os.X_OK))
                self.assertEqual(sim1.stdout.strip(), "SIM_OK")

                build2, sim2 = util.run_verilator_cached(sv, "top", tb, flags, verilator_bin=fake_bin)
                self.assertIsNone(build2)
                self.assertEqual(sim2.stdout.strip(), "SIM_OK")

                os.environ[util.GATE_JOBS_ENV] = "1"
                j1 = util.verilator_jobs()
                os.environ[util.GATE_JOBS_ENV] = "4"
                j4 = util.verilator_jobs()
                self.assertEqual(j1, util.default_jobs())
                self.assertLessEqual(j4, max(1, (os.cpu_count() or 1) // 4))
                self.assertGreaterEqual(j4, 1)
            finally:
                os.environ.clear()
                os.environ.update(saved_env)

            if sys.platform.startswith("linux"):
                slow_src = os.path.join(td, "slow_src")
                pc_dir = os.path.join(td, "pc")
                os.makedirs(slow_src, exist_ok=True)
                os.makedirs(pc_dir, exist_ok=True)
                util.write_file(os.path.join(slow_src, "lde.py"), "import time\ntime.sleep(30)\n")
                z = util.ZygoteServer(pycache_prefix=pc_dir, src_dir=slow_src, start_timeout_s=0.4)
                t0 = time.monotonic()
                started = z.start()
                dt = time.monotonic() - t0
                z.close()
                self.assertFalse(started)
                self.assertLess(dt, 4.0, f"zygote start timeout took {dt:.2f}s")


if __name__ == "__main__":
    unittest.main(verbosity=2)
