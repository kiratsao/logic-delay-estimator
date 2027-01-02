#!/usr/bin/env python3
"""Phase 1 architecture, state-registry, knob, hygiene, and pyslang probe gates."""

import ast
import importlib
import os
import random
import re
import subprocess
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
if SRC not in sys.path:
    sys.path.insert(0, SRC)

# Canonical 5-layer acyclic import DAG: module -> (layer, rank_within_layer).
# A module may only import modules with strictly lower (layer, rank).
LAYER_MAP = {
    "knobs": (0, 0),
    "compare_outputs": (0, 0),
    "sta_parser": (0, 0),
    "synth_ir": (0, 0),
    "sta_align": (0, 1),
    "fo4_state": (0, 1),
    "utils": (0, 2),
    "const_eval": (1, 0),
    "type_algebra": (1, 1),
    "ast_decl": (1, 2),
    "ast_subst": (1, 3),
    "ast_loops": (1, 4),
    "ast_inline": (1, 5),
    "ast_walk": (1, 6),
    "ast_extract": (1, 7),
    "bool_opt": (2, 0),
    "comb_models": (2, 0),
    "delay_memo": (2, 1),
    "delay_width": (2, 2),
    "delay_w31": (2, 3),
    "delay_scc_prep": (2, 4),
    "delay_walk": (2, 5),
    "delay_calc": (2, 6),
    "cache_contract": (3, 0),
    "parallel_fork": (3, 0),
    "cache_store": (3, 1),
    "incremental": (3, 2),
    "hierarchy": (4, 0),
    "reporting": (4, 0),
    "ux_cli": (4, 0),
    "cli_elab": (4, 1),
    "cli_support": (4, 2),
    "cli": (4, 3),
    "lde": (4, 4),
}

VALID_LIFECYCLES = {"reset_per_run", "clear_per_run", "preserve_across_runs", "env_config"}
VALID_ROLES = {"shared_readonly", "worker_private", "transient_scaffold", "shard_merged"}
VALID_PHASES = {"frontend", "delay_walk", "postprocess", "cross_phase"}


def _iter_internal_imports(tree, all_mods):
    """Yield (lineno, target_mod, is_top_level) for every internal import in tree."""
    top_ids = {id(n) for n in tree.body}
    for node in ast.walk(tree):
        is_top = id(node) in top_ids
        if isinstance(node, ast.Import):
            for alias in node.names:
                mod = alias.name.split(".")[0]
                if mod in all_mods:
                    yield node.lineno, mod, is_top
        elif isinstance(node, ast.ImportFrom) and node.module:
            mod = node.module.split(".")[0]
            if mod in all_mods:
                yield node.lineno, mod, is_top


class ArchitectureGatesTest(unittest.TestCase):
    def test_01_five_layer_acyclic_dag_and_no_lazy_imports(self):
        py_files = sorted(f for f in os.listdir(SRC) if f.endswith(".py"))
        all_mods = {f[:-3] for f in py_files}
        self.assertEqual(
            all_mods,
            set(LAYER_MAP.keys()),
            f"Unmapped or missing src modules: diff={all_mods ^ set(LAYER_MAP.keys())}",
        )
        violations = []
        adj = {m: set() for m in all_mods}
        for mod in sorted(all_mods):
            src_path = os.path.join(SRC, f"{mod}.py")
            with open(src_path, "r", encoding="utf-8") as fh:
                tree = ast.parse(fh.read(), filename=src_path)
            src_rank = LAYER_MAP[mod]
            for lineno, target, is_top in _iter_internal_imports(tree, all_mods):
                if not is_top:
                    violations.append(f"{mod}.py:{lineno}: forbidden lazy import of {target}")
                tgt_rank = LAYER_MAP[target]
                if tgt_rank >= src_rank:
                    violations.append(
                        f"{mod}.py:{lineno}: DAG violation {mod}{src_rank} -> {target}{tgt_rank}"
                    )
                adj[mod].add(target)
        # Explicit cycle check (Kahn's algorithm)
        indeg = {m: 0 for m in all_mods}
        for m, deps in adj.items():
            for d in deps:
                indeg[d] += 1
        q = [m for m, deg in indeg.items() if deg == 0]
        seen = 0
        while q:
            cur = q.pop()
            seen += 1
            for d in adj[cur]:
                indeg[d] -= 1
                if indeg[d] == 0:
                    q.append(d)
        self.assertEqual(seen, len(all_mods), "Cycle detected in internal module graph!")
        self.assertEqual(violations, [], "DAG/lazy-import violations:\n" + "\n".join(violations))

    def test_02_random_order_standalone_imports(self):
        mods = sorted(LAYER_MAP.keys())
        rng = random.Random(20261223)
        for trial in range(10):
            order = mods[:]
            rng.shuffle(order)
            code = (
                f"import sys; sys.path.insert(0, {SRC!r})\n"
                + "\n".join(f"import {m}" for m in order)
            )
            tests_dir = os.path.dirname(os.path.abspath(__file__))
            if tests_dir not in sys.path:
                sys.path.insert(0, tests_dir)
            import _lde_test_util as _test_util
            proc = subprocess.run(
                _test_util.python_cmd("-c", code),
                cwd=ROOT,
                env=_test_util.base_python_env(),
                capture_output=True,
                text=True,
            )
            self.assertEqual(
                proc.returncode,
                0,
                f"Random import trial {trial} failed (order={order}):\n{proc.stderr}",
            )

    def test_03_central_state_registry_coverage_and_cross_writes(self):
        import fo4_state

        # Verify every StateSpec has valid enums
        for name, spec in fo4_state.STATE_REGISTRY.items():
            self.assertEqual(spec.name, name)
            self.assertIn(spec.lifecycle, VALID_LIFECYCLES, f"Bad lifecycle for {name}")
            self.assertIn(spec.concurrency_role, VALID_ROLES, f"Bad role for {name}")
            self.assertIn(spec.phase, VALID_PHASES, f"Bad phase for {name}")

        for (modname, name), spec in fo4_state.EXTERNAL_STATE_REGISTRY.items():
            self.assertEqual(spec.name, name)
            self.assertIn(spec.lifecycle, VALID_LIFECYCLES, f"Bad lifecycle for {modname}.{name}")
            self.assertIn(spec.concurrency_role, VALID_ROLES, f"Bad role for {modname}.{name}")
            self.assertIn(spec.phase, VALID_PHASES, f"Bad phase for {modname}.{name}")

        # Verify 100% of mutable containers in fo4_state are registered
        fo4_mut = {
            n
            for n in dir(fo4_state)
            if not n.startswith("__") and isinstance(getattr(fo4_state, n), (dict, list, set))
        }
        missing_fo4 = sorted(fo4_mut - set(fo4_state.STATE_REGISTRY.keys()))
        self.assertEqual(missing_fo4, [], f"Unregistered fo4_state containers: {missing_fo4}")

        # Verify _shard_capturable() excludes registries and moved W27 scaffold counters
        capturable = set(fo4_state._shard_capturable())
        for forbidden in (
            "STATE_REGISTRY",
            "EXTERNAL_STATE_REGISTRY",
            "_W27_COST",
            "_W27_LIVE",
            "_W27_UNWOUND",
        ):
            self.assertNotIn(forbidden, capturable, f"{forbidden} must not be shard-captured")

        # Verify 100% of mutable containers in other modules are registered
        for modname in ("ast_decl", "ast_subst", "ast_loops", "ast_inline", "ast_walk", "ast_extract", "bool_opt", "cache_contract", "cache_store", "cli_elab", "cli_support", "cli", "comb_models", "delay_memo", "delay_width", "delay_w31", "delay_scc_prep", "delay_walk", "delay_calc", "hierarchy", "incremental", "parallel_fork", "sta_align", "sta_parser", "synth_ir", "utils", "ux_cli", "compare_outputs"):
            m = importlib.import_module(modname)
            mut = {
                n
                for n in dir(m)
                if not n.startswith("__") and isinstance(getattr(m, n), (dict, list, set))
            }
            reg = {n for mn, n in fo4_state.EXTERNAL_STATE_REGISTRY.keys() if mn == modname}
            missing = sorted(mut - reg)
            self.assertEqual(missing, [], f"Unregistered containers in {modname}: {missing}")

        # Static AST scan: ban unregistered cross-module global attribute writes
        internal_mods = set(LAYER_MAP.keys())
        registered_fo4 = set(fo4_state.STATE_REGISTRY.keys())
        registered_ext = set(fo4_state.EXTERNAL_STATE_REGISTRY.keys())
        unreg_writes = []
        for modname in sorted(internal_mods):
            src_path = os.path.join(SRC, f"{modname}.py")
            with open(src_path, "r", encoding="utf-8") as fh:
                tree = ast.parse(fh.read(), filename=src_path)
            for node in ast.walk(tree):
                targets = []
                if isinstance(node, ast.Assign):
                    targets = node.targets
                elif isinstance(node, ast.AugAssign):
                    targets = [node.target]
                for tgt in targets:
                    if isinstance(tgt, ast.Attribute) and isinstance(tgt.value, ast.Name):
                        owner = tgt.value.id
                        attr = tgt.attr
                        if owner in internal_mods and owner != modname:
                            if owner == "fo4_state":
                                if attr not in registered_fo4 and not attr.startswith("_"):
                                    continue
                                if attr in registered_fo4:
                                    continue
                                # Allow documented scalar/hook assignments only when present on fo4_state
                                if hasattr(fo4_state, attr):
                                    continue
                                unreg_writes.append(f"{modname}.py:{node.lineno}: {owner}.{attr}")
                            else:
                                if (owner, attr) not in registered_ext and attr.startswith("_") and attr.isupper():
                                    unreg_writes.append(f"{modname}.py:{node.lineno}: {owner}.{attr}")
        self.assertEqual(unreg_writes, [], "Unregistered cross-module writes:\n" + "\n".join(unreg_writes))

    def test_04_knob_classification_and_cache_provenance(self):
        import cache_contract
        import knobs
        import pyslang

        # Ban raw os.environ access for LDE_* outside knobs.py
        bad_env = []
        lde_re = re.compile(r"LDE_[A-Z0-9_]+")
        for modname in sorted(LAYER_MAP.keys()):
            if modname == "knobs":
                continue
            src_path = os.path.join(SRC, f"{modname}.py")
            with open(src_path, "r", encoding="utf-8") as fh:
                text = fh.read()
            tree = ast.parse(text, filename=src_path)
            for node in ast.walk(tree):
                if isinstance(node, ast.Attribute) and node.attr == "environ":
                    if isinstance(node.value, ast.Name) and node.value.id == "os":
                        bad_env.append(f"{modname}.py:{node.lineno}: raw os.environ access")
                if isinstance(node, ast.Subscript) and isinstance(node.slice, ast.Constant):
                    if isinstance(node.slice.value, str) and lde_re.fullmatch(node.slice.value):
                        if node.slice.value not in knobs.KNOB_REGISTRY:
                            bad_env.append(f"{modname}.py:{node.lineno}: unregistered {node.slice.value}")
        self.assertEqual(bad_env, [], "Raw os.environ or unregistered knob:\n" + "\n".join(bad_env))

        # Semantic fingerprint invariance against RUNTIME knobs
        base_env = {}
        fp_base = knobs.semantic_fingerprint(env=base_env)
        runtime_env = {
            "LDE_SCANCACHE_OFF": "1",
            "LDE_HEARTBEAT_S": "5",
            "LDE_TERMINAL_BUDGET_S": "120",
            "LDE_O1_MEMO": "0",
            "LDE_GC_FREEZE": "0",
            "LDE_WALKER_TRACE": "/tmp/trace.log",
            "LDE_WORKERS": "4",
        }
        self.assertEqual(fp_base, knobs.semantic_fingerprint(env=runtime_env))

        # Semantic fingerprint sensitivity to SEMANTIC knobs
        for key, val in (("LDE_W31_OFF", "1"), ("LDE_UNROLL_CAP", "128"), ("LDE_W30_OFF", "1")):
            self.assertNotEqual(fp_base, knobs.semantic_fingerprint(env={key: val}), f"{key} did not alter fingerprint")

        # Cache provenance key contract
        pk1 = cache_contract.build_provenance_key(
            ordered_inputs=["a.sv", "b.sv"],
            compilation_mode="direct",
            pyslang_version=pyslang.__version__,
            env=base_env,
        )
        pk2 = cache_contract.build_provenance_key(
            ordered_inputs=["a.sv", "b.sv"],
            compilation_mode="direct",
            pyslang_version=pyslang.__version__,
            env=runtime_env,
        )
        pk3 = cache_contract.build_provenance_key(
            ordered_inputs=["a.sv", "b.sv"],
            compilation_mode="direct",
            pyslang_version=pyslang.__version__,
            env={"LDE_W31_OFF": "1"},
        )
        self.assertEqual(pk1, pk2)
        self.assertNotEqual(pk1, pk3)

    def test_05_hygiene_and_hashes_manifest(self):
        import cli

        py_files = sorted(f for f in os.listdir(SRC) if f.endswith(".py"))
        self.assertEqual(len(py_files), 34)
        for fn in py_files:
            with open(os.path.join(SRC, fn), "rb") as fh:
                raw = fh.read()
            self.assertNotIn(b"\r", raw, f"{fn}: contains CR")
            self.assertNotIn(b"\t", raw, f"{fn}: contains TAB")
            self.assertTrue(raw.endswith(b"\n"), f"{fn}: missing trailing LF")
            for b in raw:
                self.assertLess(b, 128, f"{fn}: non-ASCII byte {b:#x}")
            for ln, line in enumerate(raw.decode("ascii").split("\n")[:-1], 1):
                self.assertFalse(line.endswith(" "), f"{fn}:{ln}: trailing whitespace")

        marker, rows = cli._report_sources_summary()
        self.assertEqual(marker, "", f"docs/HASHES.txt mismatch marker: {marker!r}")
        self.assertEqual(len(rows), 34)

    def test_06_pyslang_api_probes(self):
        import pyslang

        self.assertEqual(pyslang.__version__, "11.0.0")
        self.assertTrue(hasattr(pyslang.driver, "Driver"))
        self.assertTrue(hasattr(pyslang.syntax, "SyntaxTree"))
        self.assertTrue(hasattr(pyslang, "SourceManager"))

        sm = pyslang.SourceManager()
        buf = sm.assignText(
            "probe.sv",
            "module p(input logic [7:0] u_arr [0:3], output logic y);\n"
            "  assign y = u_arr[0][0];\n"
            "endmodule\n",
        )
        tree = pyslang.syntax.SyntaxTree.fromBuffers([buf], sm)
        comp = pyslang.ast.Compilation()
        comp.addSyntaxTree(tree)
        top = comp.getRoot().topInstances[0].body
        u_arr = top.find("u_arr")
        self.assertIsNotNone(u_arr)
        self.assertTrue(hasattr(u_arr.type, "elementType"))
        self.assertEqual(int(u_arr.type.elementType.bitWidth), 8)
        self.assertTrue(hasattr(pyslang.syntax, "ScopedNameSyntax"))
        self.assertTrue(hasattr(pyslang.syntax.SyntaxKind, "ScopedName"))


if __name__ == "__main__":
    unittest.main(verbosity=2)
