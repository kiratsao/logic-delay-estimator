#!/usr/bin/env python3
"""Wave 5B gates: T0/T1/T2 evaluation harness, scaling laws, rename-invariance, and anti-cheat."""

import json
import os
import shutil
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
TESTS = os.path.dirname(os.path.abspath(__file__))
for _p in (SRC, TESTS):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import _lde_test_util as _test_util
import eval_harness
import sv_generators
import ux_cli


class Phase5BEvalGatesTest(unittest.TestCase):
    def test_01_t0_coverage_anomaly_census_and_determinism(self):
        res = eval_harness.run_t0_gates()
        self.assertTrue(res["passed"], f"T0 failed: {res['failures']}")
        self.assertEqual(res["schema_version"], 1)
        self.assertEqual(len(res["checked"]), 5)
        raw_json = ux_cli._json_dumps_strict(res)
        self.assertEqual(json.loads(raw_json)["tier"], "T0")

    @unittest.skipIf(_test_util.is_fast_profile(), "yosys/verilator 5-style equiv skipped in fast profile")
    def test_02_t1_five_style_equivalence_yosys_verilator(self):
        details, failures = eval_harness._check_five_styles()
        self.assertEqual(failures, [], f"5-style failures: {failures}")
        self.assertEqual(len(details["base"]["sim_hashes"]), 5)
        self.assertEqual(len(details["extra"]["sim_hashes"]), 5)
        self.assertEqual(len(set(details["base"]["sim_hashes"].values())), 1)
        self.assertEqual(len(set(details["extra"]["sim_hashes"].values())), 1)
        for style in sorted(details["base"]["lde_comb"]):
            self.assertGreater(
                details["extra"]["lde_comb"][style],
                details["base"]["lde_comb"][style],
                f"non-monotonic style {style}",
            )

    def test_03_t1_identifier_scrambling_rename_invariance(self):
        results, failures = eval_harness._check_rename_invariance(seed=1337)
        self.assertEqual(failures, [], f"rename-invariance failures: {failures}")
        self.assertEqual(len(results), 7)
        self.assertIn("wrap_cc_lzc32", results)
        self.assertIn("wrap_cc_popcount32", results)

    def test_04_t1_parametric_scaling_laws(self):
        details, failures = eval_harness._check_scaling_laws()
        self.assertEqual(failures, [], f"scaling failures: {failures}")
        self.assertEqual(details["cam_priority"], details["cam_priority_break"])
        self.assertEqual(details["cam_priority"], details["cam_priority_sticky"])
        self.assertTrue(eval_harness._cam_log_scaling_ok(details["cam_priority"]))
        self.assertTrue(eval_harness._mux_log_scaling_ok(details["wide_onehot_mux"]))
        self.assertTrue(eval_harness._chain_linear_scaling_ok(details["serial_carry_chain"]))

    @unittest.skipIf(_test_util.is_fast_profile(), "verilator fuzzer crosscheck skipped in fast profile")
    def test_05_t1_seed_isolated_fuzzer_verilator_crosscheck(self):
        s1 = sv_generators.gen_random_sv_expr_module(seed=20261, count=10, module_name="fuzz_a")
        s2 = sv_generators.gen_random_sv_expr_module(seed=20262, count=10, module_name="fuzz_a")
        self.assertNotEqual(s1, s2, "fuzzer output must vary with seed")
        f1, err1 = eval_harness._check_expr_fuzzer(seed=20261)
        f2, err2 = eval_harness._check_expr_fuzzer(seed=20262)
        self.assertEqual(err1, [], f"fuzzer seed 20261 failed: {err1}")
        self.assertEqual(err2, [], f"fuzzer seed 20262 failed: {err2}")
        self.assertEqual(f1["paths"], 10)
        self.assertEqual(f2["paths"], 10)
        self.assertNotEqual(f1["sim_hash"], f2["sim_hash"])

    def test_06_t2_cached_yosys_truth_ratchet_and_verdict_json(self):
        prev_pycache = os.environ.pop("PYTHONPYCACHEPREFIX", None)
        try:
            verdict = eval_harness.run_t2_gates(truth_dir=eval_harness.DEFAULT_TRUTH_DIR)
        finally:
            if prev_pycache is not None:
                os.environ["PYTHONPYCACHEPREFIX"] = prev_pycache
        self.assertTrue(verdict["manifest_ok"], verdict.get("failures"))
        self.assertTrue(verdict["passed"], verdict.get("failures"))
        self.assertEqual(verdict["schema_version"], 1)
        self.assertLess(verdict["elapsed_s"], 30.0)
        metrics = verdict["metrics"]
        self.assertGreaterEqual(metrics["endpoint_match_rate"], 0.90)
        self.assertEqual(metrics["unsupported_count"], 0)
        encoded = ux_cli._json_dumps_strict(verdict)
        decoded = json.loads(encoded)
        self.assertEqual(decoded["tier"], "T2")
        with self.assertRaises(ValueError):
            ux_cli._json_dumps_strict({"bad": float("nan")})

    def test_07_t2_tamper_detection_and_mutation_sanity(self):
        mut = eval_harness.run_mutation_sanity(truth_dir=eval_harness.DEFAULT_TRUTH_DIR)
        self.assertTrue(mut["passed"], f"mutation sanity failed: {mut}")
        self.assertTrue(mut["mutations"]["tampered_manifest"]["rejected"])
        self.assertTrue(mut["mutations"]["inverted_delays"]["rejected"])
        self.assertTrue(mut["mutations"]["dropped_endpoints"]["rejected"])
        # Unexpected extra file under truth_dir must also fail closed.
        with tempfile.TemporaryDirectory(prefix="lde_extra_truth_") as td:
            tcopy = os.path.join(td, "truth")
            shutil.copytree(eval_harness.DEFAULT_TRUTH_DIR, tcopy)
            with open(os.path.join(tcopy, "sneaky_extra.txt"), "w", encoding="utf-8", newline="\n") as fh:
                fh.write("extra\n")
            ok_man, issues = eval_harness.verify_truth_manifest(tcopy)
            self.assertFalse(ok_man)
            self.assertTrue(any("unexpected file" in s for s in issues), issues)

    def test_08_verifier_round1_keep_regressions(self):
        import math
        import subprocess
        import pyslang

        # KEEP-1: Yosys formal equivalence passes for style_packed_struct and catches 1-bit bug.
        with tempfile.TemporaryDirectory(prefix="lde_p5b_r1_") as td:
            fam = sv_generators.gen_five_style_family(extra_stage=False)
            ref_p = os.path.join(td, "style_assign.sv")
            ps_p = os.path.join(td, "style_packed_struct.sv")
            ps_bad_p = os.path.join(td, "style_packed_struct_bad.sv")
            with open(ref_p, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(fam["style_assign"])
            with open(ps_p, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(fam["style_packed_struct"])
            bad_ps = fam["style_packed_struct"].replace("ops.v2 - ops.v3", "(ops.v2 - ops.v3) ^ 8'h01", 1)
            self.assertNotEqual(bad_ps, fam["style_packed_struct"])
            with open(ps_bad_p, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(bad_ps)
            if not _test_util.is_fast_profile():
                for cand, expect_rc in ((ps_p, 0), (ps_bad_p, 1)):
                    ys_cmd = (
                        f"read_verilog -sv {ref_p}; hierarchy -check -top style_assign; proc; flatten; opt; design -stash gold; "
                        f"read_verilog -sv {cand}; hierarchy -check -top style_packed_struct; proc; flatten; opt; "
                        "design -copy-from gold -as style_assign style_assign; "
                        "equiv_make style_assign style_packed_struct equiv; "
                        "prep -top equiv; async2sync; equiv_simple; equiv_induct; equiv_status -assert"
                    )
                    yp = subprocess.run(["yosys", "-q", "-p", ys_cmd], capture_output=True, text=True)
                    self.assertEqual(yp.returncode, expect_rc, yp.stderr)

            # NOTE-1: duplicate manifest entry (bogus then real) must fail closed.
            tcopy = os.path.join(td, "truth")
            shutil.copytree(eval_harness.DEFAULT_TRUTH_DIR, tcopy)
            mpath = os.path.join(tcopy, "MANIFEST.sha256")
            with open(mpath, "r", encoding="utf-8") as fh:
                mlines = fh.readlines()
            with open(mpath, "w", encoding="utf-8", newline="\n") as fh:
                fh.write("0" * 64 + "  thresholds.json\n")
                fh.writelines(mlines)
            ok_man, issues = eval_harness.verify_truth_manifest(tcopy)
            self.assertFalse(ok_man)
            self.assertTrue(any("duplicate manifest entry" in s for s in issues), issues)

        # KEEP-2 + NOTE-2: tightened scaling predicates reject log/sqrt/tiny-slope chains and flat/linear CAM/mux.
        self.assertFalse(eval_harness._chain_linear_scaling_ok({4: 4.0, 8: 6.0, 16: 8.0}))  # O(log N)
        self.assertFalse(eval_harness._chain_linear_scaling_ok({4: 4.0, 8: 2.0 * math.sqrt(8), 16: 8.0}))  # O(sqrt N)
        self.assertFalse(eval_harness._chain_linear_scaling_ok({4: 1.0, 8: 1.01, 16: 1.02}))  # tiny slope
        self.assertTrue(eval_harness._chain_linear_scaling_ok({4: 32.1, 8: 62.5, 16: 123.3}))  # O(N)
        self.assertFalse(eval_harness._cam_log_scaling_ok({4: 5.0, 8: 5.0, 16: 5.0, 32: 5.0}))  # flat
        self.assertFalse(eval_harness._cam_log_scaling_ok({4: 1.0, 8: 1.4, 16: 2.2, 32: 3.8}))  # linear c=0.1
        self.assertTrue(eval_harness._cam_log_scaling_ok({4: 12.4, 8: 14.1, 16: 15.8, 32: 17.5}))
        self.assertFalse(eval_harness._mux_log_scaling_ok({4: 5.0, 8: 5.0, 16: 5.0}))  # flat
        self.assertFalse(eval_harness._mux_log_scaling_ok({4: 1.0, 8: 1.8, 16: 3.4}))  # linear c=0.2
        self.assertTrue(eval_harness._mux_log_scaling_ok({4: 5.4, 8: 6.4, 16: 7.4}))

        # KEEP-3: multiline backslash-continued `define macros remain untouched.
        ml_sv = (
            "`define MULTI(x) \\\n"
            "  ((x) + foo)\n"
            "module top_ml(input logic a, output logic y);\n"
            "  assign y = `MULTI(a);\n"
            "endmodule\n"
        )
        scr_ml, rmap_ml = sv_generators.scramble_sv_sources({"ml.sv": ml_sv}, seed=77)
        self.assertIn("`define MULTI(x) \\\n  ((x) + foo)\n", scr_ml["ml.sv"])
        self.assertIn(f"module {rmap_ml['top_ml']}(", scr_ml["ml.sv"])

        # KEEP-4: named ports colliding with non-keyword method names are renamed consistently;
        # real expression method calls (.size(), .next(2)) stay intact; pyslang elaborates cleanly.
        port_sv = (
            "module sub(input logic size, input logic first, output logic y);\n"
            "  assign y = size & first;\n"
            "endmodule\n"
            "module m(input logic size, input logic first, output logic y, output int sz);\n"
            "  int arr [$];\n"
            "  sub u(.size(size), .first(first), .y(y));\n"
            "  assign sz = arr.size();\n"
            "endmodule\n"
        )
        scr_p, rmap_p = sv_generators.scramble_sv_sources({"p.sv": port_sv}, seed=88)
        out_p = scr_p["p.sv"]
        self.assertIn(f".{rmap_p['size']}({rmap_p['size']})", out_p)
        self.assertIn(f".{rmap_p['first']}({rmap_p['first']})", out_p)
        self.assertIn(f"{rmap_p['arr']}.size()", out_p)
        sm = pyslang.SourceManager()
        buf = sm.assignText("scr.sv", out_p)
        tree = pyslang.syntax.SyntaxTree.fromBuffers([buf], sm)
        comp = pyslang.ast.Compilation()
        comp.addSyntaxTree(tree)
        errs = [d for d in comp.getAllDiagnostics() if d.isError()]
        self.assertEqual(errs, [], f"pyslang errors on scrambled port module: {errs}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
