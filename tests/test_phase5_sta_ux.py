#!/usr/bin/env python3
"""Wave 5A gates: generic STA parser, SDFF netlist levels, prefix-tree aligner, and zero-pyslang UX CLI."""

import gzip
import json
import os
import shutil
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

import sta_align
import sta_parser
import utils
import ux_cli


def _run_lde(args_list, extra_env=None):
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    if extra_env:
        env.update(extra_env)
    cmd = [sys.executable, "-B", os.path.join(SRC, "lde.py")] + list(args_list)
    return subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True)


def _run_lde_check_no_pyslang(args_list):
    probe = (
        f"import sys, time; sys.path.insert(0, {SRC!r}); "
        f"sys.argv = ['lde.py'] + {list(args_list)!r}; "
        "import lde; "
        "t0 = time.perf_counter(); rc = 0\n"
        "try:\n"
        "  lde.main()\n"
        "except SystemExit as e:\n"
        "  rc = e.code if isinstance(e.code, int) else 0\n"
        "dt = time.perf_counter() - t0\n"
        "loaded = 'pyslang' in sys.modules\n"
        "sys.stderr.write(f'__PROBE__ rc={rc} dt={dt:.4f} pyslang={loaded}\\n')\n"
        "sys.exit(rc)\n"
    )
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    return subprocess.run([sys.executable, "-B", "-c", probe], cwd=ROOT, env=env, capture_output=True, text=True)


def _parse_probe(stderr_txt):
    for ln in stderr_txt.splitlines():
        if ln.startswith("__PROBE__ "):
            parts = dict(tok.split("=", 1) for tok in ln[len("__PROBE__ "):].split())
            return int(parts["rc"]), float(parts["dt"]), parts["pyslang"] == "True"
    raise AssertionError(f"Missing probe line in stderr:\n{stderr_txt}")


class Phase5STAUxTest(unittest.TestCase):
    def test_01_zero_pyslang_subsecond_cli_and_tier1(self):
        for args in (
            ["--help"],
            ["--version"],
            ["doctor", "--json"],
            ["summary", "--help"],
            ["explain", "--help"],
            ["diff", "--help"],
            ["sta", "--help"],
        ):
            p = _run_lde_check_no_pyslang(args)
            rc, dt, loaded = _parse_probe(p.stderr)
            self.assertEqual(rc, 0, f"{args}: {p.stdout}\n{p.stderr}")
            self.assertFalse(loaded, f"{args} unexpectedly imported pyslang")
            self.assertLess(dt, 1.0, f"{args} took {dt:.3f}s (>= 1.0s)")

        # Verify Tier-1 warm cache hit also runs without importing pyslang.
        sv_p = os.path.join(TESTS, "rtl", "t01_basic_comb.sv")
        with tempfile.TemporaryDirectory(prefix="lde_p5_t1_") as td:
            cache_p = os.path.join(td, "t01.ldec")
            j_cold = os.path.join(td, "cold.json")
            j_warm = os.path.join(td, "warm.json")
            p_c = _run_lde([
                "--top", "t01_basic_comb", "--terminal-only", "--no-report",
                "--cache", cache_p, "--format", "json", "-o", j_cold, sv_p,
            ])
            self.assertEqual(p_c.returncode, 0, p_c.stdout + p_c.stderr)
            p_w = _run_lde_check_no_pyslang([
                "--top", "t01_basic_comb", "--terminal-only", "--no-report",
                "--cache", cache_p, "--format", "json", "-o", j_warm, sv_p,
            ])
            rc, dt, loaded = _parse_probe(p_w.stderr)
            self.assertEqual(rc, 0, p_w.stdout + p_w.stderr)
            self.assertFalse(loaded, "Tier-1 warm hit imported pyslang!")
            self.assertLess(dt, 1.0, f"Tier-1 warm hit took {dt:.3f}s")
            self.assertIn("Tier-1 warm hit:", p_w.stdout)
            with open(j_cold, "rb") as fc, open(j_warm, "rb") as fw:
                self.assertEqual(fc.read(), fw.read())

    def test_02_sta_parser_streaming_gzip_bom_wrap_multiview(self):
        rpt_txt = (
            "\ufeffTime Unit: 1ps\n"
            "Capacitance Unit: 1pF\n"
            "Scenario: ss_0p72v\n"
            "Startpoint: u_a/r0_reg (rising edge-triggered flip-flop clocked by clk)\n"
            "Endpoint: u_b/very_long_endpoint_name_reg[3] (rising edge-triggered flip-flop clocked by clk)\n"
            "Path Group: reg2reg\n"
            "Path Type: max\n"
            "Point                                    Cap      Incr      Path\n"
            "----------------------------------------------------------------\n"
            "clock clk (rise edge)                             0.00      0.00\n"
            "u_a/r0_reg/Q (DFF_X1)                    0.02pF   120.00    120.00 r\n"
            "u_b/buf1/Z (BUF_X2)                      0.01pF    30.00    150.00 r\n"
            "u_b/very_long_wrapped_gate_inst/ZN\n"
            "  (NAND2_X1)                             0.03pF    50.00    200.00 f\n"
            "u_b/very_long_endpoint_name_reg[3]/D (SDFF_X1)     0.00     200.00 f\n"
            "data arrival time                                           200.00\n"
            "data required time                                          250.00\n"
            "slack (MET)                                                  50.00\n"
            "\n"
            "Scenario: ff_0p99v\n"
            "Startpoint: u_a/r0_reg\n"
            "Endpoint: u_b/very_long_endpoint_name_reg[3]\n"
            "Path Group: reg2reg\n"
            "Path Type: max\n"
            "Point                                    Incr      Path\n"
            "u_a/r0_reg/Q (DFF_X1)                    80.00     80.00 r\n"
            "u_b/g1/ZN (NOR2_X1)                      40.00    120.00 f\n"
            "u_b/very_long_endpoint_name_reg[3]/D (SDFF_X1)  0.00  120.00 f\n"
            "data arrival time                                 120.00\n"
            "data required time                                250.00\n"
            "slack (MET)                                       130.00\n"
            "\n"
            "Startpoint: u_a/r0_reg\n"
            "Endpoint: u_b/hold_ep_reg\n"
            "Path Group: hold_chk\n"
            "Path Type: min\n"
            "slack (MET)                                        10.00\n"
            "\n"
            "Startpoint: u_a/r0_reg\n"
            "Endpoint: u_b/rem_ep_reg\n"
            "Path Group: removal\n"
            "Path Type: removal\n"
            "slack (MET)                                        15.00\n"
            "\n"
            "Startpoint: u_a/r0_reg\n"
            "Endpoint: u_b/rec_ep_reg\n"
            "Path Group: recovery\n"
            "Path Type: recovery\n"
            "slack (MET)                                        20.00\n"
            "\n"
            "Startpoint: u_a/r0_reg\n"
            "Endpoint: u_b/mpw_ep_reg\n"
            "Path Group: min_pulse_width\n"
            "Path Type: min_pulse_width\n"
            "slack (MET)                                        25.00\n"
        )
        with tempfile.TemporaryDirectory(prefix="lde_p5_sta_") as td:
            plain_p = os.path.join(td, "sta.rpt")
            gz_p = os.path.join(td, "sta.rpt.gz")
            bad_gz_p = os.path.join(td, "bad.rpt.gz")
            with open(plain_p, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(rpt_txt)
            with gzip.open(gz_p, "wt", encoding="utf-8", newline="\n") as fh:
                fh.write(rpt_txt)
            with open(bad_gz_p, "wb") as fh:
                fh.write(b"\x1f\x8bcorrupt_gzip_bytes")

            sr_plain = sta_parser.parse_report_timing(plain_p)
            sr_gz = sta_parser.parse_report_timing(gz_p)
            self.assertEqual(sr_plain.paths, sr_gz.paths)
            self.assertEqual(len(sr_plain.paths), 2)
            self.assertEqual(sr_plain.views, ("ss_0p72v", "ff_0p99v"))
            self.assertEqual(sr_plain.skipped_checks, {"min": 1, "min_pulse_width": 1, "recovery": 1, "removal": 1})

            p0 = sr_plain.paths[0]
            self.assertAlmostEqual(p0.launch_clk_q_ns, 0.12, places=6)
            self.assertAlmostEqual(p0.comb_delay_ns, 0.08, places=6)
            self.assertAlmostEqual(p0.data_arrival_ns, 0.20, places=6)
            self.assertAlmostEqual(p0.slack_ns, 0.05, places=6)
            self.assertEqual(p0.raw_levels, 2)
            self.assertEqual(p0.func_levels, 1)
            self.assertEqual(p0.stages[0].cap_ff, 20.0)
            self.assertEqual(p0.stages[2].pin, "u_b/very_long_wrapped_gate_inst/ZN")

            worst = sta_parser.aggregate_worst_view(sr_plain.paths)
            self.assertEqual(worst["u_b/very_long_endpoint_name_reg[3]"].view, "ss_0p72v")

            with self.assertRaises(sta_parser.STAParseError):
                sta_parser.parse_report_timing(plain_p, strict_views=True)
            sr_f = sta_parser.parse_report_timing(plain_p, view_filter="ff_0p99v", strict_views=True)
            self.assertEqual(len(sr_f.paths), 1)
            self.assertEqual(sr_f.paths[0].view, "ff_0p99v")
            with self.assertRaises(sta_parser.STAParseError):
                sta_parser.parse_report_timing(plain_p, view_filter="nonexistent")
            with self.assertRaises(sta_parser.STAParseError):
                sta_parser.parse_report_timing(bad_gz_p)

    def test_03_sdff_netlist_levels_and_yosys_integration(self):
        netlist = {
            "modules": {
                "top_nl": {
                    "attributes": {"top": "00000000000000000000000000000001"},
                    "ports": {
                        "a": {"direction": "input", "bits": [2]},
                        "b": {"direction": "input", "bits": [3]},
                        "c": {"direction": "input", "bits": [4]},
                        "y": {"direction": "output", "bits": [10]},
                    },
                    "cells": {
                        "g1": {"type": "NAND2", "port_directions": {"A": "input", "B": "input", "Y": "output"},
                               "connections": {"A": [2], "B": [3], "Y": [5]}},
                        "g2": {"type": "BUF_X1", "port_directions": {"A": "input", "Y": "output"},
                               "connections": {"A": [5], "Y": [6]}},
                        "g3": {"type": "NOR2", "port_directions": {"A": "input", "B": "input", "Y": "output"},
                               "connections": {"A": [6], "B": [4], "Y": [7]}},
                        "g4": {"type": "INV_X1", "port_directions": {"A": "input", "Y": "output"},
                               "connections": {"A": [7], "Y": [8]}},
                        "u_ff_scan_off": {
                            "type": "SDFF_X1",
                            "port_directions": {"D": "input", "SI": "input", "SE": "input", "Q": "output"},
                            "connections": {"D": [5], "SI": [8], "SE": ["0"], "Q": [9]},
                        },
                        "u_ff_scan_func": {
                            "type": "SDFF_X1",
                            "port_directions": {"D": "input", "SI": "input", "SE": "input", "Q": "output"},
                            "connections": {"D": [5], "SI": [8], "SE": [4], "Q": [10]},
                        },
                    },
                }
            }
        }
        with tempfile.TemporaryDirectory(prefix="lde_p5_nl_") as td:
            nl_p = os.path.join(td, "nl.json")
            with open(nl_p, "w", encoding="utf-8") as fh:
                json.dump(netlist, fh)
            res = sta_parser.analyze_netlist_levels(nl_p)
            self.assertEqual(res["top_module"], "top_nl")
            ep_off = res["endpoints"]["top_nl.u_ff_scan_off"]
            ep_func = res["endpoints"]["top_nl.u_ff_scan_func"]
            self.assertFalse(ep_off["sdff_functional_se"])
            self.assertEqual(ep_off["raw_levels"], 1)
            self.assertEqual(ep_off["func_levels"], 1)
            self.assertTrue(ep_func["sdff_functional_se"])
            self.assertEqual(ep_func["raw_levels"], 4)
            self.assertEqual(ep_func["func_levels"], 2)
            self.assertEqual(res["sdff_functional_se_count"], 1)

            # Liberty arc filtering ignores non-arc input pin B on CUSTOM2.
            res_arc = sta_parser.analyze_netlist_levels(
                nl_p,
                liberty_arcs={"NOR2": [("B", "Y")]},
            )
            self.assertEqual(res_arc["endpoints"]["top_nl.u_ff_scan_func"]["func_levels"], 1)

            # Live Yosys write_json integration when yosys is available.
            if shutil.which("yosys"):
                sv_p = os.path.join(td, "y_top.sv")
                yo_j = os.path.join(td, "y_out.json")
                with open(sv_p, "w", encoding="utf-8", newline="\n") as fh:
                    fh.write(
                        "module y_top(input clk, input a, input b, input c, output reg q);\n"
                        "  wire w = (a & b) ^ c;\n"
                        "  always @(posedge clk) q <= w;\n"
                        "endmodule\n"
                    )
                yp = subprocess.run(
                    ["yosys", "-q", "-p", f"read_verilog -sv {sv_p}; proc; opt; techmap; write_json {yo_j}"],
                    capture_output=True, text=True,
                )
                self.assertEqual(yp.returncode, 0, yp.stderr)
                yres = sta_parser.analyze_netlist_levels(yo_j, top_module="y_top")
                self.assertGreaterEqual(yres["max_raw_levels"], 1)
                self.assertGreaterEqual(yres["max_func_levels"], 1)

    def test_04_prefix_tree_alignment_fail_closed_bus_dedup_and_stats(self):
        lde_paths = [
            {"endpoint": "top.u_a.gen_0.data_q[0]_dpin", "total_fo4": 12.0, "comb_fo4": 8.5},
            {"endpoint": "top.u_a.gen_0.data_q[1]_dpin", "total_fo4": 15.0, "comb_fo4": 11.5},
            {"endpoint": "top.u_b.dup_q_dpin", "total_fo4": 9.0, "comb_fo4": 5.5},
            {"endpoint": "top.u_c.dup_q_dpin", "total_fo4": 10.0, "comb_fo4": 6.5},
            {"endpoint": "top.u_m.merged_q_dpin", "total_fo4": 18.0, "comb_fo4": 14.5},
            {"endpoint": "top.u_other.out_q_dpin", "total_fo4": 7.0, "comb_fo4": 3.5},
            {"endpoint": "top.u_p.wide_reg_dpin", "total_fo4": 22.0, "comb_fo4": 18.5},
        ]
        after_paths = [dict(r, comb_fo4=r["comb_fo4"] + 1.0, total_fo4=r["total_fo4"] + 1.0) for r in lde_paths]
        synth_map = {
            "merged_flops": {"m_alias_reg": "top.u_m.merged_q_dpin"},
            "deleted_flops": ["u_dead/dead_reg"],
            "icg_groups": {"u_icg/en": ["top.u_b.dup_q_dpin", "top.u_c.dup_q_dpin"]},
        }
        trie = sta_align.EndpointPrefixTree([p["endpoint"] for p in lde_paths])
        self.assertEqual(trie.align_endpoint("top/u_a/gen_0/data_q_reg[0]/D")["status"], "matched")
        self.assertEqual(trie.align_endpoint("u_a/data_q[0]/D")["match_mode"], "gen_exact")
        self.assertEqual(trie.align_endpoint("u_m/m_alias_reg")["status"], "unmatched")
        self.assertEqual(trie.align_endpoint("m_alias_reg", synth_map=synth_map)["lde_endpoint"], "top.u_m.merged_q_dpin")
        self.assertEqual(trie.align_endpoint("u_dead/dead_reg", synth_map=synth_map)["reason"], "deleted_in_synth")
        self.assertEqual(trie.align_endpoint("u_icg/en", synth_map=synth_map)["reason"], "ambiguous_many_to_one")
        self.assertEqual(trie.align_endpoint("dup_q_reg/D")["reason"], "ambiguous_many_to_one")
        self.assertEqual(trie.align_endpoint("out_q_reg/D", root_prefix="top.u_a")["reason"], "out_of_target_root")
        self.assertEqual(trie.align_endpoint("wrong_top/u_a/gen_0/data_q[0]")["reason"], "prefix_mismatch")
        self.assertEqual(trie.align_endpoint("")["reason"], "no_rtl_name")
        self.assertEqual(trie.align_endpoint("top/nope/wid_reg")["reason"], "absent")

        def _sp(ep, comb, slack, grp="reg2reg"):
            return sta_parser.STAPath(
                startpoint="s", endpoint=ep, path_group=grp, canonical_group=grp,
                path_type="max", view="v1", launch_clk_q_ns=0.1, comb_delay_ns=comb,
                data_arrival_ns=comb + 0.1, data_required_ns=1.0, slack_ns=slack,
                raw_levels=2, func_levels=2, is_clock_gating=False, stages=(),
            )

        sta_list = [
            _sp("top/u_a/gen_0/data_q[0]/D", 0.4, 0.5),
            _sp("top/u_a/gen_0/data_q[1]/D", 0.6, 0.3),
            _sp("m_alias_reg", 0.9, 0.1),
            _sp("top/u_other/out_q/D", 0.2, 0.7),
            _sp("top/u_p/wide_reg/D", 1.1, -0.2),
        ]
        # Bus dedup collapses data_q[0] and data_q[1] to data_q[1] (max delay / min slack).
        aligned = sta_align.align_sta_to_lde(
            sta_list, lde_paths, synth_map=synth_map, after_lde_paths=after_paths,
            bus_dedup=True, max_per_group=2,
        )
        self.assertEqual(aligned["matched_count"], 4)
        self.assertEqual(len(aligned["matched"]), 2)
        self.assertEqual(aligned["stats"]["spearman"], 1.0)
        self.assertIn("after_stats", aligned)
        # Verify max_per_group does not mask root-scope rejections.
        scoped = sta_align.align_sta_to_lde(sta_list, lde_paths, root_prefix="top.u_a", max_per_group=1)
        self.assertEqual(scoped["matched_count"], 2)
        self.assertEqual(len(scoped["matched"]), 1)
        self.assertEqual(scoped["unmatched_reasons"].get("out_of_target_root"), 2)
        # NaN-safe single-point / zero-variance correlation returns None.
        one = sta_align.align_sta_to_lde([_sp("top/u_other/out_q/D", 0.2, 0.7)], lde_paths)
        self.assertIsNone(one["stats"]["spearman"])
        self.assertIsNone(one["stats"]["pearson_r"])

    def test_05_doctor_summary_confidence_stage_sum_and_precedence(self):
        with tempfile.TemporaryDirectory(prefix="lde_p5_ux_") as td:
            # Doctor clean exit 0
            p_doc = _run_lde(["doctor", "--json"])
            self.assertEqual(p_doc.returncode, 0, p_doc.stdout + p_doc.stderr)
            doc_obj = json.loads(p_doc.stdout)
            self.assertEqual(doc_obj["schema_version"], 1)
            self.assertEqual(doc_obj["checks"]["pyslang_version"], "11.0.0")

            # Doctor corrupt cache exit 1
            bad_c = os.path.join(td, "bad.ldec")
            with open(bad_c, "wb") as fh:
                fh.write(b"BAD")
            p_bad = _run_lde(["doctor", "--cache", bad_c, "--json"])
            self.assertEqual(p_bad.returncode, 1)

            # Threshold precedence: CLI > profile:corner > profile:default > default
            prof_p = os.path.join(td, "prof.json")
            with open(prof_p, "w", encoding="utf-8") as fh:
                json.dump({"threshold": 15.0, "corners": {"fast": {"threshold": 12.0}}}, fh)
            self.assertEqual(ux_cli.resolve_threshold(9.0, prof_p, "fast"), (9.0, "cli"))
            self.assertEqual(ux_cli.resolve_threshold(None, prof_p, "fast"), (12.0, "profile:corner:fast"))
            self.assertEqual(ux_cli.resolve_threshold(None, prof_p, "missing"), (15.0, "profile:default"))
            self.assertEqual(ux_cli.resolve_threshold(None, None, None, default_val=20.0), (20.0, "default"))

            # Strict NaN/Inf rejection in both ux_cli and utils.export_report.
            with self.assertRaises(ValueError):
                ux_cli._json_dumps_strict({"bad": float("nan")})
            with self.assertRaises(ValueError):
                ux_cli._json_dumps_strict({"bad": float("inf")})
            with self.assertRaises(ValueError):
                utils.export_report(
                    [{"rank": 1, "endpoint": "a", "total_fo4": float("nan"), "stages": []}],
                    "json", os.path.join(td, "nan.json"), "t", None,
                )

            # Mutually exclusive confidence buckets + FN risk + stage-sum mismatch detection.
            rpt = {
                "metadata": {"top_module": "m_ux", "total_paths": 4},
                "paths": [
                    {"rank": 1, "endpoint": "m.hc_dpin", "total_fo4": 25.0, "comb_fo4": 21.5, "ff_overhead": 3.5,
                     "stages": [{"delay": 21.5, "operator": "Add", "signal": "m.x"}, {"delay": 3.5, "operator": "FF Overhead", "signal": "-> m.hc_dpin"}]},
                    {"rank": 2, "endpoint": "m.ic_dpin", "total_fo4": 22.0, "comb_fo4": 18.5, "ff_overhead": 3.5,
                     "stages": [{"delay": 18.5, "operator": "LoopBreak", "signal": "m.y"}, {"delay": 3.5, "operator": "FF Overhead", "signal": "-> m.ic_dpin"}]},
                    {"rank": 3, "endpoint": "m.icg_en", "total_fo4": 18.0, "comb_fo4": 14.5, "ff_overhead": 3.5,
                     "is_clock_gating": True, "fanout": 128,
                     "stages": [{"delay": 14.5, "operator": "TIMEOUT", "signal": "m.t"}, {"delay": 3.5, "operator": "FF Overhead", "signal": "-> m.icg_en"}]},
                    {"rank": 4, "endpoint": "m.bad_sum", "total_fo4": 10.0, "comb_fo4": 6.5, "ff_overhead": 3.5,
                     "stages": [{"delay": 1.0, "operator": "And", "signal": "m.z"}]},
                ],
            }
            rj = os.path.join(td, "ux.json")
            with open(rj, "w", encoding="utf-8") as fh:
                json.dump(rpt, fh)
            p_sum = _run_lde(["summary", "--lde-json", rj, "--threshold", "20", "--json"])
            self.assertEqual(p_sum.returncode, 2)  # stage_sum mismatch
            so = json.loads(p_sum.stdout)
            self.assertFalse(so["stage_sum_check"]["ok"])
            conf = so["confidence"]
            self.assertEqual(conf["high_confidence_violations"], ["m.hc_dpin"])
            self.assertEqual(conf["incomplete_cut_violations"], ["m.ic_dpin"])
            self.assertEqual(set(conf["high_confidence_violations"]) & set(conf["incomplete_cut_violations"]), set())
            self.assertEqual(conf["clock_gating_violations"], ["m.icg_en"])
            self.assertEqual(conf["timeout_audit"], ["m.icg_en"])
            self.assertEqual(conf["fn_risk_passing"][0]["endpoint"], "m.icg_en")

    def test_06_explain_and_diff_rtl_locator_and_rename_matcher(self):
        with tempfile.TemporaryDirectory(prefix="lde_p5_ed_") as td:
            rtl_dir = os.path.join(td, "rtl")
            os.makedirs(rtl_dir)
            with open(os.path.join(rtl_dir, "top.sv"), "w", encoding="utf-8", newline="\n") as fh:
                fh.write(
                    "module top(input logic clk, input logic a, b, output logic q_main);\n"
                    "  logic sig_drv;\n"
                    "  sub u0(.y(sig_drv));\n"
                    "  assign sig_drv = a ^ b;\n"
                    "  always_ff @(posedge clk) sig_drv <= a & b;\n"
                    "endmodule\n"
                )
            b_rpt = {
                "metadata": {"top_module": "top"},
                "paths": [
                    {"rank": 1, "endpoint": "top.u.sig_drv_dpin", "total_fo4": 18.0, "comb_fo4": 14.5, "ff_overhead": 3.5,
                     "startpoint": "top.a", "worst_operator": "Add",
                     "stages": [{"delay": 14.5, "operator": "Add", "signal": "top.a"}, {"delay": 3.5, "operator": "FF Overhead", "signal": "-> top.u.sig_drv_dpin"}]},
                    {"rank": 2, "endpoint": "top.u.old_name[2]_dpin", "total_fo4": 12.0, "comb_fo4": 8.5, "ff_overhead": 3.5,
                     "stages": [{"delay": 8.5, "operator": "Xor", "signal": "top.b"}, {"delay": 3.5, "operator": "FF Overhead", "signal": "-> top.u.old_name[2]_dpin"}]},
                    {"rank": 3, "endpoint": "top.u.amb1[0]_dpin", "total_fo4": 6.0, "comb_fo4": 2.5, "ff_overhead": 3.5, "stages": []},
                    {"rank": 4, "endpoint": "top.u.amb2[0]_dpin", "total_fo4": 6.0, "comb_fo4": 2.5, "ff_overhead": 3.5, "stages": []},
                ],
            }
            a_rpt = {
                "metadata": {"top_module": "top"},
                "paths": [
                    {"rank": 1, "endpoint": "top.u.sig_drv_dpin", "total_fo4": 22.0, "comb_fo4": 18.5, "ff_overhead": 3.5,
                     "startpoint": "top.a", "worst_operator": "Add",
                     "stages": [{"delay": 18.5, "operator": "Add", "signal": "top.a"}, {"delay": 3.5, "operator": "FF Overhead", "signal": "-> top.u.sig_drv_dpin"}]},
                    {"rank": 2, "endpoint": "top.u.new_name[2]_dpin", "total_fo4": 10.0, "comb_fo4": 6.5, "ff_overhead": 3.5,
                     "stages": [{"delay": 6.5, "operator": "Xor", "signal": "top.b"}, {"delay": 3.5, "operator": "FF Overhead", "signal": "-> top.u.new_name[2]_dpin"}]},
                    {"rank": 3, "endpoint": "top.u.new_amb1[0]_dpin", "total_fo4": 6.0, "comb_fo4": 2.5, "ff_overhead": 3.5, "stages": []},
                    {"rank": 4, "endpoint": "top.u.new_amb2[0]_dpin", "total_fo4": 6.0, "comb_fo4": 2.5, "ff_overhead": 3.5, "stages": []},
                ],
            }
            bp = os.path.join(td, "b.json")
            ap = os.path.join(td, "a.json")
            with open(bp, "w", encoding="utf-8") as fh:
                json.dump(b_rpt, fh)
            with open(ap, "w", encoding="utf-8") as fh:
                json.dump(a_rpt, fh)

            p_ex = _run_lde([
                "explain", "--lde-json", bp, "--endpoint", "*sig_drv*",
                "--from", "top.a", "--through", "top.a", "--compare", ap,
                "--rtl-root", rtl_dir, "--json",
            ])
            self.assertEqual(p_ex.returncode, 0, p_ex.stdout + p_ex.stderr)
            ex = json.loads(p_ex.stdout)
            self.assertEqual(ex["rtl_location"]["kind"], "driver")
            self.assertEqual(ex["rtl_location"]["location"], "top.sv:4-5")
            self.assertEqual(ex["compare"]["delta_total_fo4"], -4.0)
            self.assertEqual(ex["runner_ups"][0]["endpoint"], "top.u.old_name[2]_dpin")
            self.assertEqual(ex["runner_ups"][0]["margin"], 6.0)

            p_df = _run_lde(["diff", "--before", bp, "--after", ap, "--threshold", "20", "--json"])
            self.assertEqual(p_df.returncode, 0, p_df.stdout + p_df.stderr)
            df = json.loads(p_df.stdout)
            self.assertEqual(df["exact_count"], 1)
            self.assertEqual(df["renamed_count"], 1)
            self.assertEqual(len(df["ambiguous_renames"]), 1)
            self.assertEqual(df["new_violations"], ["top.u.sig_drv_dpin"])
            self.assertEqual(df["regressed_count"], 1)
            self.assertEqual(df["improved_count"], 1)

    def test_07_end_to_end_pulp_corpus_ux_workflow(self):
        if TESTS not in sys.path:
            sys.path.insert(0, TESTS)
        from manifest import GOLDEN_CASES
        by_id = {c["case_id"]: c for c in GOLDEN_CASES}
        case = by_id["wrap_cc_fifo8"]
        files = [os.path.join(ROOT, f) for f in case["files"]]
        with tempfile.TemporaryDirectory(prefix="lde_p5_pulp_") as td:
            cache_p = os.path.join(td, "fifo.ldec")
            j_cold = os.path.join(td, "cold.json")
            j_warm = os.path.join(td, "warm.json")
            base = ["--top", case["top"], "--terminal-only", "--no-report"] + list(case["args"])
            pc = _run_lde(base + ["--cache", cache_p, "--format", "json", "-o", j_cold] + files)
            pw = _run_lde(base + ["--cache", cache_p, "--format", "json", "-o", j_warm] + files)
            self.assertEqual(pc.returncode, 0, pc.stdout + pc.stderr)
            self.assertEqual(pw.returncode, 0, pw.stdout + pw.stderr)
            self.assertIn("Tier-1 warm hit:", pw.stdout)

            p_sum = _run_lde_check_no_pyslang(["summary", "--lde-json", j_warm, "--json"])
            rc, _dt, loaded = _parse_probe(p_sum.stderr)
            self.assertEqual(rc, 0, p_sum.stdout + p_sum.stderr)
            self.assertFalse(loaded)
            so = json.loads(p_sum.stdout)
            self.assertEqual(so["schema_version"], 1)
            self.assertTrue(so["stage_sum_check"]["ok"])
            first_ep = so["top_paths"][0]["endpoint"]

            p_ex = _run_lde_check_no_pyslang(["explain", "--lde-json", j_warm, "--endpoint", first_ep, "--json"])
            rc, _dt, loaded = _parse_probe(p_ex.stderr)
            self.assertEqual(rc, 0, p_ex.stdout + p_ex.stderr)
            self.assertFalse(loaded)
            self.assertEqual(json.loads(p_ex.stdout)["endpoint"], first_ep)

            p_df = _run_lde_check_no_pyslang(["diff", "--before", j_cold, "--after", j_warm, "--json"])
            rc, _dt, loaded = _parse_probe(p_df.stderr)
            self.assertEqual(rc, 0, p_df.stdout + p_df.stderr)
            self.assertFalse(loaded)
            df = json.loads(p_df.stdout)
            self.assertEqual(df["regressed_count"], 0)
            self.assertEqual(df["improved_count"], 0)

            sta_p = os.path.join(td, "fifo.rpt")
            with open(sta_p, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(
                    f"Startpoint: s\nEndpoint: {first_ep.replace('.', '/')}\n"
                    "Path Group: reg2reg\nPath Type: max\n"
                    "Point Incr Path\nu/g/Z (NAND2_X1) 0.10 0.10 r\n"
                    "data arrival time 0.10\nslack (MET) 0.50\n"
                )
            p_sta = _run_lde_check_no_pyslang(["sta", "--sta-report", sta_p, "--lde-json", j_warm, "--json"])
            rc, _dt, loaded = _parse_probe(p_sta.stderr)
            self.assertEqual(rc, 0, p_sta.stdout + p_sta.stderr)
            self.assertFalse(loaded)
            self.assertEqual(json.loads(p_sta.stdout)["alignment"]["matched_count"], 1)

    def test_08_verifier_round1_keep_regressions(self):
        with tempfile.TemporaryDirectory(prefix="lde_p5_r1_") as td:
            # KEEP-1: literal nan/inf and invalid/overflow unit multipliers raise STAParseError.
            bad_reports = {
                "arr_nan": (
                    "Startpoint: s\nEndpoint: e\nPath Group: reg2reg\nPath Type: max\n"
                    "data arrival time nan\nslack (MET) 0.50\n"
                ),
                "req_inf": (
                    "Startpoint: s\nEndpoint: e\nPath Group: reg2reg\nPath Type: max\n"
                    "data arrival time 0.50\ndata required time inf\nslack (MET) 0.50\n"
                ),
                "slack_ninf": (
                    "Startpoint: s\nEndpoint: e\nPath Group: reg2reg\nPath Type: max\n"
                    "data arrival time 0.50\nslack (VIOLATED) -inf\n"
                ),
                "stage_incr_nan": (
                    "Startpoint: s\nEndpoint: e\nPath Group: reg2reg\nPath Type: max\n"
                    "Point Incr Path\nu/g/Z (NAND2_X1) nan 0.10 r\n"
                    "data arrival time 0.10\nslack (MET) 0.50\n"
                ),
                "stage_path_inf": (
                    "Startpoint: s\nEndpoint: e\nPath Group: reg2reg\nPath Type: max\n"
                    "Point Incr Path\nu/g/Z (NAND2_X1) 0.10 inf r\n"
                    "data arrival time 0.10\nslack (MET) 0.50\n"
                ),
                "stage_cap_nan": (
                    "Startpoint: s\nEndpoint: e\nPath Group: reg2reg\nPath Type: max\n"
                    "Point Cap Incr Path\nu/g/Z (NAND2_X1) nanpF 0.10 0.10 r\n"
                    "data arrival time 0.10\nslack (MET) 0.50\n"
                ),
                "unit_1e999": "Time Unit: 1e999ns\n",
                "unit_123": "Time Unit: 1.2.3ps\n",
                "unit_nanps": "Time Unit: nanps\n",
                "unit_zero": "Time Unit: 0ps\n",
            }
            for tag, body in bad_reports.items():
                rp = os.path.join(td, f"{tag}.rpt")
                with open(rp, "w", encoding="utf-8", newline="\n") as fh:
                    fh.write(body)
                with self.assertRaises(sta_parser.STAParseError, msg=f"case {tag} did not raise"):
                    sta_parser.parse_report_timing(rp)

            # KEEP-2: Launch FF /CK + /Q pair records /Q incr as launch_clk_q_ns.
            ckq_rpt = os.path.join(td, "ckq.rpt")
            with open(ckq_rpt, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(
                    "Startpoint: u_a/r0_reg\nEndpoint: u_b/r1_reg/D\n"
                    "Path Group: reg2reg\nPath Type: max\n"
                    "Point Incr Path\n"
                    "u_a/r0_reg/CK (DFF_X1) 0.00 0.00 r\n"
                    "u_a/r0_reg/Q (DFF_X1) 0.12 0.12 r\n"
                    "u_b/g1/ZN (NAND2_X1) 0.08 0.20 f\n"
                    "u_b/r1_reg/D (DFF_X1) 0.00 0.20 f\n"
                    "data arrival time 0.20\nslack (MET) 0.80\n"
                )
            p_ckq = sta_parser.parse_report_timing(ckq_rpt).paths[0]
            self.assertAlmostEqual(p_ckq.launch_clk_q_ns, 0.12, places=6)
            self.assertAlmostEqual(p_ckq.comb_delay_ns, 0.08, places=6)
            self.assertEqual(p_ckq.raw_levels, 1)
            self.assertEqual(p_ckq.func_levels, 1)

            two_row_rpt = os.path.join(td, "two_row.rpt")
            with open(two_row_rpt, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(
                    "Startpoint: u_a/r0_reg\nEndpoint: u_a/r0_reg/Q\n"
                    "Path Group: reg2reg\nPath Type: max\n"
                    "Point Incr Path\n"
                    "u_a/r0_reg/CK (DFF_X1) 0.00 0.00 r\n"
                    "u_a/r0_reg/Q (DFF_X1) 0.12 0.12 r\n"
                    "data arrival time 0.12\nslack (MET) 0.88\n"
                )
            p_two = sta_parser.parse_report_timing(two_row_rpt).paths[0]
            self.assertAlmostEqual(p_two.launch_clk_q_ns, 0.12, places=6)
            self.assertAlmostEqual(p_two.comb_delay_ns, 0.0, places=6)
            self.assertEqual(p_two.raw_levels, 0)
            self.assertEqual(p_two.func_levels, 0)

            # KEEP-3: Generate-label lookahead is positionally sound and fail-closed.
            t_single = sta_align.EndpointPrefixTree(["top.u_a.gen_0.data_q_dpin"])
            self.assertEqual(t_single.align_endpoint("top/u_a/gen_1/data_q/D")["status"], "unmatched")
            self.assertEqual(t_single.align_endpoint("u_a/data_q/D")["match_mode"], "gen_exact")
            self.assertEqual(t_single.align_endpoint("u_a/data_q/D")["lde_endpoint"], "top.u_a.gen_0.data_q_dpin")

            t_plus_ungen = sta_align.EndpointPrefixTree(["top.u_a.gen_0.data_q_dpin", "top.u_a.data_q_dpin"])
            self.assertEqual(t_plus_ungen.align_endpoint("top/u_a/gen_1/data_q/D")["status"], "unmatched")

            t_nested = sta_align.EndpointPrefixTree(["top.u_a.gen_0.u_sub.gen_1.data_q_dpin"])
            self.assertEqual(t_nested.align_endpoint("top/u_a/u_sub/gen_0/data_q/D")["status"], "unmatched")

            t_root_gen = sta_align.EndpointPrefixTree(["gen_0.data_q_dpin"])
            self.assertEqual(t_root_gen.align_endpoint("top/gen_1/data_q/D")["status"], "unmatched")

            t_amb_gen = sta_align.EndpointPrefixTree(["top.u_a.gen_0.data_q_dpin", "top.u_a.gen_1.data_q_dpin"])
            self.assertEqual(t_amb_gen.align_endpoint("u_a/data_q/D")["reason"], "ambiguous_many_to_one")

            # KEEP-4: Negative profile thresholds and bool CLI threshold are rejected.
            for idx, prof_obj in enumerate((
                {"threshold": -5.0},
                {"corners": {"ss": {"threshold": -1.0}}},
                {"corners": {"ss": -2.0}},
            )):
                pp = os.path.join(td, f"bad_prof_{idx}.json")
                with open(pp, "w", encoding="utf-8") as fh:
                    json.dump(prof_obj, fh)
                with self.assertRaises(ValueError):
                    ux_cli.resolve_threshold(None, pp, "ss")
            with self.assertRaises(ValueError):
                ux_cli.resolve_threshold(True)

            # NOTE 2: clone suffix before reg suffix.
            self.assertEqual(sta_align.normalize_endpoint_segments("sig_reg[0]_dup1")[0], ("sig[0]",))

            # NOTE 3: slash normalization in root_prefix.
            self.assertEqual(
                t_single.align_endpoint("data_q/D", root_prefix="top/u_a")["status"],
                "matched",
            )

            # NOTE 4: non-finite inputs to _spearman return None.
            self.assertIsNone(sta_align._spearman([float("nan"), 1.0, 2.0], [1.0, 2.0, 3.0]))

            # NOTE 5: icg_threshold validation.
            with self.assertRaises(ValueError):
                ux_cli.classify_confidence_and_risk([], 20.0, icg_threshold=-1.0)
            with self.assertRaises(ValueError):
                ux_cli.classify_confidence_and_risk([], 20.0, icg_threshold=float("nan"))

            # NOTE 7: doctor reports missing cache distinctly from corrupt cache.
            missing_c = os.path.join(td, "does_not_exist.ldec")
            p_miss = _run_lde(["doctor", "--cache", missing_c, "--json"])
            self.assertEqual(p_miss.returncode, 1)
            miss_obj = json.loads(p_miss.stdout)
            self.assertTrue(any("missing cache file" in e for e in miss_obj["errors"]))

            # NOTE 8: RTL locator ignores // and /* */ comments and preserves line numbers.
            rtl_dir = os.path.join(td, "rtl_cmt")
            os.makedirs(rtl_dir)
            with open(os.path.join(rtl_dir, "cmt.sv"), "w", encoding="utf-8", newline="\n") as fh:
                fh.write(
                    "module cmt(input logic a, output logic y);\n"
                    "  // assign y = 1'b0;\n"
                    "  /* multi-line comment\n"
                    "     assign y = 1'b1;\n"
                    "  */\n"
                    "  assign y = a; // real driver line 6\n"
                    "endmodule\n"
                )
            loc = ux_cli._locate_rtl_source(rtl_dir, "top.y")
            self.assertEqual(loc["kind"], "driver")
            self.assertEqual(loc["location"], "cmt.sv:6")

    def test_09_verifier_round2_keep_regressions(self):
        with tempfile.TemporaryDirectory(prefix="lde_p5_r2_") as td:
            # KEEP-1: post-CTS zero-comb and single-row paths must not leak clock latency into comb_delay_ns.
            cases = (
                (
                    "cts_b2b",
                    "Startpoint: u_a/r0_reg\nEndpoint: u_b/r1_reg/D\n"
                    "Path Group: reg2reg\nPath Type: max\nPoint Incr Path\n"
                    "u_a/r0_reg/CK (DFF_X1) 0.50 0.50 r\n"
                    "u_a/r0_reg/Q (DFF_X1) 0.12 0.62 r\n"
                    "u_b/r1_reg/D (DFF_X1) 0.00 0.62 r\n"
                    "data arrival time 0.62\nslack (MET) 0.38\n",
                    0.12, 0.0,
                ),
                (
                    "cts_two_row",
                    "Startpoint: u_a/r0_reg\nEndpoint: u_a/r0_reg/Q\n"
                    "Path Group: reg2reg\nPath Type: max\nPoint Incr Path\n"
                    "u_a/r0_reg/CK (DFF_X1) 0.50 0.50 r\n"
                    "u_a/r0_reg/Q (DFF_X1) 0.12 0.62 r\n"
                    "data arrival time 0.62\nslack (MET) 0.38\n",
                    0.12, 0.0,
                ),
                (
                    "cts_clk_hdr_q",
                    "Startpoint: u_a/r0_reg\nEndpoint: u_b/r1_reg/D\n"
                    "Path Group: reg2reg\nPath Type: max\nPoint Incr Path\n"
                    "clock clk (rise edge) 0.50 0.50\n"
                    "u_a/r0_reg/Q (DFF_X1) 0.12 0.62 r\n"
                    "u_b/r1_reg/D (DFF_X1) 0.00 0.62 r\n"
                    "data arrival time 0.62\nslack (MET) 0.38\n",
                    0.12, 0.0,
                ),
                (
                    "single_launch_q",
                    "Startpoint: u_a/r0_reg\nEndpoint: u_a/r0_reg/Q\n"
                    "Path Group: reg2reg\nPath Type: max\nPoint Incr Path\n"
                    "u_a/r0_reg/Q (DFF_X1) 0.12 0.12 r\n"
                    "data arrival time 0.12\nslack (MET) 0.88\n",
                    0.12, 0.0,
                ),
                (
                    "single_capture_d",
                    "Startpoint: in_a\nEndpoint: u_b/r1_reg/D\n"
                    "Path Group: in2reg\nPath Type: max\nPoint Incr Path\n"
                    "u_b/r1_reg/D (DFF_X1) 0.00 0.25 r\n"
                    "data arrival time 0.25\nslack (MET) 0.75\n",
                    0.0, 0.25,
                ),
            )
            for tag, body, exp_clk_q, exp_comb in cases:
                rp = os.path.join(td, f"{tag}.rpt")
                with open(rp, "w", encoding="utf-8", newline="\n") as fh:
                    fh.write(body)
                p = sta_parser.parse_report_timing(rp).paths[0]
                self.assertAlmostEqual(p.launch_clk_q_ns, exp_clk_q, places=6, msg=tag)
                self.assertAlmostEqual(p.comb_delay_ns, exp_comb, places=6, msg=tag)
                self.assertEqual(p.raw_levels, 0, msg=tag)
                self.assertEqual(p.func_levels, 0, msg=tag)

            # NOTE-1: finite stage increments summing to inf raise STAParseError.
            ovf_rpt = os.path.join(td, "sum_ovf.rpt")
            with open(ovf_rpt, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(
                    "Startpoint: s\nEndpoint: e\nPath Group: reg2reg\nPath Type: max\n"
                    "Point Incr Path\n"
                    "u/g1/Z (NAND2_X1) 1e308 1e308 r\n"
                    "u/g2/Z (NAND2_X1) 1e308 1e308 f\n"
                    "data arrival time 1e308\nslack (MET) 0.0\n"
                )
            with self.assertRaises(sta_parser.STAParseError):
                sta_parser.parse_report_timing(ovf_rpt)

            # KEEP-2: invalid scalar/dict corner thresholds fail closed without falling through.
            bad_profiles = (
                {"corners": {"ss": "10"}},
                {"corners": {"ss": True}},
                {"corners": {"ss": None}},
                {"corners": {"ss": {}}},
                {"threshold": 15, "corners": {"ss": "bad"}},
                {"threshold": None},
            )
            for idx, prof_obj in enumerate(bad_profiles):
                pp = os.path.join(td, f"r2_bad_prof_{idx}.json")
                with open(pp, "w", encoding="utf-8") as fh:
                    json.dump(prof_obj, fh)
                with self.assertRaises(ValueError, msg=f"profile {prof_obj!r} did not raise"):
                    ux_cli.resolve_threshold(None, pp, "ss")
            with self.assertRaises(ValueError):
                ux_cli.resolve_threshold(cli_val="10")

            # NOTE-4: classify_confidence_and_risk rejects string thresholds.
            with self.assertRaises(ValueError):
                ux_cli.classify_confidence_and_risk([], "10")
            with self.assertRaises(ValueError):
                ux_cli.classify_confidence_and_risk([], 20.0, icg_threshold="5")

            # NOTE-5: inline block comments preserve separator and string literals are neutralized.
            rtl_dir = os.path.join(td, "rtl_str")
            os.makedirs(rtl_dir)
            with open(os.path.join(rtl_dir, "str_cmt.sv"), "w", encoding="utf-8", newline="\n") as fh:
                fh.write(
                    "module str_cmt(input logic a, output logic z);\n"
                    "  localparam string S = \"assign z = 5;\";\n"
                    "  /* multi\n"
                    "     line */\n"
                    "  assign/*mid*/z = a;\n"
                    "endmodule\n"
                )
            loc = ux_cli._locate_rtl_source(rtl_dir, "top.z")
            self.assertEqual(loc["kind"], "driver")
            self.assertEqual(loc["location"], "str_cmt.sv:5")


if __name__ == "__main__":
    unittest.main(verbosity=2)
