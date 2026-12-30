#!/usr/bin/env python3
"""Wave 5C gates: function ElseClause inlining, _node_width mux isolation, sticky-flag CAM lowering, and Wave 4B R2 NOTE hardening."""

import json
import os
import shutil
import subprocess
import sys
import tempfile
import types
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
TESTS = os.path.dirname(os.path.abspath(__file__))
if SRC not in sys.path:
    sys.path.insert(0, SRC)
if TESTS not in sys.path:
    sys.path.insert(0, TESTS)

import _lde_test_util as _test_util  # noqa: E402
import ast_extract  # noqa: E402
import const_eval  # noqa: E402
import eval_harness  # noqa: E402
import fo4_state  # noqa: E402
import parallel_fork  # noqa: E402
import pyslang  # noqa: E402
import sv_generators  # noqa: E402
import ux_cli  # noqa: E402


def _run_lde_json(sv_text, top_name, terminal_only=True):
    with tempfile.TemporaryDirectory(prefix=f"lde_p5c_{top_name}_") as td:
        sv_p = _test_util.write_file(os.path.join(td, f"{top_name}.sv"), sv_text)
        res = _test_util.run_lde_json(
            [sv_p],
            top_name,
            terminal_only=terminal_only,
            require_rc_zero=True,
            temp_prefix=f"lde_p5c_out_{top_name}_",
        )
        proc = res["proc"]
        if proc.returncode != 0 or res["data"] is None:
            raise AssertionError(f"LDE failed for {top_name} (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}")
        return res["data"]


def _yosys_equiv(gold_sv, gold_top, gate_sv, gate_top):
    with tempfile.TemporaryDirectory(prefix="lde_p5c_ys_") as td:
        gp = os.path.join(td, f"{gold_top}.sv")
        cp = os.path.join(td, f"{gate_top}.sv")
        with open(gp, "w", encoding="ascii", newline="\n") as fh:
            fh.write(gold_sv)
        with open(cp, "w", encoding="ascii", newline="\n") as fh:
            fh.write(gate_sv)
        ys = (
            f"read_verilog -sv {gp}; hierarchy -check -top {gold_top}; proc; flatten; opt; design -stash gold; "
            f"read_verilog -sv {cp}; hierarchy -check -top {gate_top}; proc; flatten; opt; "
            f"design -copy-from gold -as {gold_top} {gold_top}; "
            f"equiv_make {gold_top} {gate_top} equiv; "
            "prep -top equiv; async2sync; equiv_simple; equiv_induct; equiv_status -assert"
        )
        return subprocess.run(["yosys", "-q", "-p", ys], capture_output=True, text=True)


def _extract_sticky_from_sv(sv_text, mod_name):
    sm = pyslang.SourceManager()
    buf = sm.assignText(f"{mod_name}.sv", sv_text)
    tree = pyslang.syntax.SyntaxTree.fromBuffers([buf], sm)
    mod_json = json.loads(tree.root.to_json())
    found = []

    def _walk(node, local_map, active_conds):
        if not isinstance(node, dict):
            return
        k = node.get("kind", "")
        if k == "ForLoopStatement":
            lv, iv, bnd, cop, stp, _r = ast_extract._extract_for_bounds(node, {})
            if lv is not None and iv is not None and bnd is not None and cop is not None and stp is not None:
                found.append(
                    ast_extract._detect_sticky_first_hit_for(
                        node, local_map, lv, active_conds=active_conds, const_map={}
                    )
                )
            return
        if k == "ExpressionStatement":
            ex = node.get("expr", {})
            if isinstance(ex, dict) and ex.get("kind") == "AssignmentExpression":
                nm = ast_extract.extract_single_name(ex.get("left", {}))
                if nm:
                    local_map[nm] = ex.get("right", {})
            return
        if k == "ConditionalStatement":
            pred = ast_extract._extract_predicate_expr(node.get("predicate"))
            sub_conds = list(active_conds) + ([pred] if isinstance(pred, dict) else [])
            if isinstance(node.get("statement"), dict):
                _walk(node["statement"], local_map, sub_conds)
            if isinstance(node.get("elseClause"), dict):
                _walk(node["elseClause"], dict(local_map), active_conds)
            return
        if k == "ElseClause":
            if isinstance(node.get("clause"), dict):
                _walk(node["clause"], local_map, active_conds)
            return
        for vv in node.values():
            if isinstance(vv, dict):
                _walk(vv, local_map, active_conds)
            elif isinstance(vv, list):
                for it in vv:
                    if isinstance(it, dict):
                        _walk(it, local_map, active_conds)

    _walk(mod_json, {}, [])
    return found


def _max_comb_by_ep(data):
    return {r["endpoint"]: r["comb_fo4"] for r in data.get("paths", [])}


class Phase5CModelingTest(unittest.TestCase):
    def test_01_function_else_clause_inlining_and_zero_spread(self):
        # 5-style families must achieve 0.00 FO4 spread on both base and extra.
        for extra, expect_comb in ((False, 11.1), (True, 24.7)):
            fam = sv_generators.gen_five_style_family(extra_stage=extra)
            combs = {}
            for sname, sv in sorted(fam.items()):
                rep = _run_lde_json(sv, sname)
                combs[sname] = max(p["comb_fo4"] for p in rep["paths"])
            spread = round(max(combs.values()) - min(combs.values()), 6)
            self.assertEqual(spread, 0.0, f"extra={extra} spread={spread} combs={combs}")
            for sname, val in combs.items():
                self.assertEqual(val, expect_comb, f"extra={extra} {sname}: {val} != {expect_comb}")

        # Minimal SV functions: if/else, 4-way if/else-if/else, nested if/else.
        cases = [
            (
                "fn_if_else_ref",
                "module fn_if_else_ref(input logic s, input logic [7:0] a, b, output logic [7:0] y);\n"
                "  assign y = s ? (a + b) : (a ^ b);\n"
                "endmodule\n",
                "fn_if_else_dut",
                "module fn_if_else_dut(input logic s, input logic [7:0] a, b, output logic [7:0] y);\n"
                "  function automatic [7:0] f(input logic sel, input [7:0] x0, x1);\n"
                "    if (sel) f = x0 + x1;\n"
                "    else f = x0 ^ x1;\n"
                "  endfunction\n"
                "  assign y = f(s, a, b);\n"
                "endmodule\n",
                7.7,
            ),
            (
                "fn_nested_ref",
                "module fn_nested_ref(input logic s0, s1, input logic [7:0] a, b, c, output logic [7:0] y);\n"
                "  assign y = s0 ? (s1 ? (a + b) : (a - c)) : (b ^ c);\n"
                "endmodule\n",
                "fn_nested_dut",
                "module fn_nested_dut(input logic s0, s1, input logic [7:0] a, b, c, output logic [7:0] y);\n"
                "  function automatic [7:0] f(input logic c0, c1, input [7:0] x0, x1, x2);\n"
                "    reg [7:0] t;\n"
                "    begin\n"
                "      if (c0) begin\n"
                "        if (c1) t = x0 + x1;\n"
                "        else t = x0 - x2;\n"
                "      end else begin\n"
                "        t = x1 ^ x2;\n"
                "      end\n"
                "      f = t;\n"
                "    end\n"
                "  endfunction\n"
                "  assign y = f(s0, s1, a, b, c);\n"
                "endmodule\n",
                9.4,
            ),
        ]
        for ref_top, ref_sv, dut_top, dut_sv, expect in cases:
            if not _test_util.is_fast_profile():
                yp = _yosys_equiv(ref_sv, ref_top, dut_sv, dut_top)
                self.assertEqual(yp.returncode, 0, f"Yosys equiv failed for {dut_top}: {yp.stderr}")
            rep_d = _run_lde_json(dut_sv, dut_top, terminal_only=False)
            comb_d = max(p["comb_fo4"] for p in rep_d["paths"])
            self.assertEqual(comb_d, expect, f"{dut_top}: {comb_d} != {expect}")

    def test_02_node_width_mux_predicate_isolation_and_monotonicity(self):
        # Commutativity + zero-arm + equality width isolation (selector must never leak).
        sv_lr = (
            "module mw_lr(input logic [1:0] sel, input logic [7:0] a, b, input logic [3:0] c, output logic [7:0] y);\n"
            "  assign y = ((sel == 2'd0) ? a : b) + {4'd0, c};\n"
            "endmodule\n"
        )
        sv_rl = (
            "module mw_rl(input logic [1:0] sel, input logic [7:0] a, b, input logic [3:0] c, output logic [7:0] y);\n"
            "  assign y = {4'd0, c} + ((sel == 2'd0) ? a : b);\n"
            "endmodule\n"
        )
        sv_z = (
            "module mw_z(input logic [1:0] sel, input logic [7:0] a, b, output logic [7:0] y);\n"
            "  assign y = ((sel == 2'd0) ? 0 : a) + b;\n"
            "endmodule\n"
        )
        sv_eq = (
            "module mw_eq(input logic [1:0] sel, input logic [7:0] a, b, output logic y);\n"
            "  assign y = ((sel == 2'd0) ? a : b) == 8'h5a;\n"
            "endmodule\n"
        )
        r_lr = _run_lde_json(sv_lr, "mw_lr", terminal_only=False)
        r_rl = _run_lde_json(sv_rl, "mw_rl", terminal_only=False)
        r_z = _run_lde_json(sv_z, "mw_z", terminal_only=False)
        r_eq = _run_lde_json(sv_eq, "mw_eq", terminal_only=False)
        for tag, rep, op_pat in (
            ("mw_lr", r_lr, "Compound +/-"),
            ("mw_rl", r_rl, "Compound +/-"),
            ("mw_z", r_z, "Compound +/-"),
            ("mw_eq", r_eq, "Eq"),
        ):
            hits = [s for s in rep["paths"][0]["stages"] if op_pat in s.get("operator", "")]
            self.assertTrue(hits, f"{tag} missing {op_pat}: {rep['paths'][0]['stages']}")
            self.assertEqual(hits[-1]["bit_width"], 8, f"{tag} wrong width: {hits[-1]}")
        self.assertEqual(r_lr["paths"][0]["comb_fo4"], r_rl["paths"][0]["comb_fo4"])

        # Width monotonicity: 4b -> 8b -> 16b strictly increases delay, selector width 2b vs 4b invariant.
        delays = {}
        for dw in (4, 8, 16):
            sv_m = (
                f"module mw_d{dw}(input logic [1:0] sel, input logic [{dw - 1}:0] a, b, c, output logic [{dw - 1}:0] y);\n"
                f"  assign y = ((sel == 2'd0) ? a : b) + c;\n"
                "endmodule\n"
            )
            delays[dw] = _run_lde_json(sv_m, f"mw_d{dw}", terminal_only=False)["paths"][0]["comb_fo4"]
        self.assertLess(delays[4], delays[8])
        self.assertLess(delays[8], delays[16])

        sv_s4 = (
            "module mw_s4(input logic [3:0] sel, input logic [7:0] a, b, c, output logic [7:0] y);\n"
            "  assign y = ((sel == 4'd0) ? a : b) + c;\n"
            "endmodule\n"
        )
        r_s4 = _run_lde_json(sv_s4, "mw_s4", terminal_only=False)
        adds_s4 = [s for s in r_s4["paths"][0]["stages"] if "Compound +/-" in s.get("operator", "")]
        self.assertEqual(adds_s4[-1]["bit_width"], 8)

        # Verilator 2-state simulation equivalence between style_assign and style_function (extra=True).
        if not _test_util.is_fast_profile():
            fam = sv_generators.gen_five_style_family(extra_stage=True)
            hashes = {}
            with tempfile.TemporaryDirectory(prefix="lde_p5c_vsim_") as td:
                for sname in ("style_assign", "style_function"):
                    sv_p = os.path.join(td, f"{sname}.sv")
                    with open(sv_p, "w", encoding="ascii", newline="\n") as fh:
                        fh.write(fam[sname])
                    tb_code = sv_generators.gen_five_style_verilator_tb(sname, n_vectors=256, seed=2026)
                    hashes[sname] = eval_harness._verilator_sim_hash(sv_p, sname, tb_code, td)
            self.assertEqual(hashes["style_assign"], hashes["style_function"])

    def test_03_sticky_flag_priority_encoder_variants_and_yosys_equiv(self):
        # Scaling match across N = 4, 8, 16, 32 against rev_overwrite and break_loop.
        for n in (4, 8, 16, 32):
            sv_rev = sv_generators.gen_cam_priority(n, width=8, module_name=f"c_rev_{n}", style="rev_overwrite")
            sv_brk = sv_generators.gen_cam_priority(n, width=8, module_name=f"c_brk_{n}", style="break_loop")
            sv_stk = sv_generators.gen_cam_priority(n, width=8, module_name=f"c_stk_{n}", style="sticky_flag")
            d_rev = max(p["comb_fo4"] for p in _run_lde_json(sv_rev, f"c_rev_{n}")["paths"])
            d_brk = max(p["comb_fo4"] for p in _run_lde_json(sv_brk, f"c_brk_{n}")["paths"])
            d_stk = max(p["comb_fo4"] for p in _run_lde_json(sv_stk, f"c_stk_{n}")["paths"])
            self.assertEqual(d_stk, d_rev, f"N={n}: sticky={d_stk} != rev={d_rev}")
            self.assertEqual(d_stk, d_brk, f"N={n}: sticky={d_stk} != brk={d_brk}")

        # 5 syntactically valid sticky-flag variants proven equivalent via Yosys equiv_induct.
        base_rev = sv_generators.gen_cam_priority(8, width=8, module_name="cam_gold", style="rev_overwrite")
        rev_mc = base_rev.replace("if (match_vec[i])", "if (valid[i] && (tags[i * 8 +: 8] == key))", 1)
        base_stk = sv_generators.gen_cam_priority(8, width=8, module_name="cam_v", style="sticky_flag")
        variants = {
            "and_flag_first": (base_stk, base_rev),
            "and_swapped": (base_stk.replace("!hit_v_d && match_vec[i]", "match_vec[i] && !hit_v_d", 1), base_rev),
            "multi_conjunct": (
                base_stk.replace(
                    "!hit_v_d && match_vec[i]",
                    "!hit_v_d && valid[i] && (tags[i * 8 +: 8] == key)",
                    1,
                ),
                rev_mc,
            ),
            "eq_zero": (base_stk.replace("!hit_v_d && match_vec[i]", "(hit_v_d == 1'b0) && match_vec[i]", 1), base_rev),
            "nested_if": (
                base_stk.replace(
                    "      if (!hit_v_d && match_vec[i]) begin\n"
                    "        hit_v_d = 1'b1;\n"
                    "        hit_idx_d = i[2:0];\n"
                    "        hit_data_d = datas[i * 8 +: 8];\n"
                    "      end",
                    "      if (!hit_v_d) begin\n"
                    "        if (match_vec[i]) begin\n"
                    "          hit_v_d = 1'b1;\n"
                    "          hit_idx_d = i[2:0];\n"
                    "          hit_data_d = datas[i * 8 +: 8];\n"
                    "        end\n"
                    "      end",
                    1,
                ),
                base_rev,
            ),
        }
        gold_cache = {}
        for vname, (vsv, ref_sv) in variants.items():
            if not _test_util.is_fast_profile():
                yp = _yosys_equiv(base_rev, "cam_gold", vsv, "cam_v")
                self.assertEqual(yp.returncode, 0, f"Yosys equiv failed for {vname}: {yp.stderr}")
            if ref_sv not in gold_cache:
                gmap = _max_comb_by_ep(_run_lde_json(ref_sv, "cam_gold"))
                gold_cache[ref_sv] = {k.split(".", 1)[1]: v for k, v in gmap.items()}
            vmap = _max_comb_by_ep(_run_lde_json(vsv, "cam_v"))
            vvals = {k.split(".", 1)[1]: v for k, v in vmap.items()}
            self.assertEqual(vvals, gold_cache[ref_sv], f"{vname}: {vvals} != {gold_cache[ref_sv]}")

    def test_04_sticky_flag_fail_closed_counterexamples(self):
        # (a) Loop-varying LHS must be rejected (and Yosys confirms it differs from reverse overwrite).
        sv_var_lhs = (
            "module ce_var_lhs(input logic [3:0] m, input logic [3:0] d, output logic hit, output logic [3:0] out);\n"
            "  integer i;\n"
            "  always_comb begin\n"
            "    hit = 1'b0;\n"
            "    out = 4'd0;\n"
            "    for (i = 0; i < 4; i = i + 1) begin\n"
            "      if (!hit && m[i]) begin\n"
            "        hit = 1'b1;\n"
            "        out[i] = d[i];\n"
            "      end\n"
            "    end\n"
            "  end\n"
            "endmodule\n"
        )
        sv_var_rev = sv_var_lhs.replace("module ce_var_lhs", "module ce_var_rev").replace(
            "for (i = 0; i < 4; i = i + 1) begin\n      if (!hit && m[i]) begin",
            "for (i = 3; i >= 0; i = i - 1) begin\n      if (m[i]) begin",
        )
        if not _test_util.is_fast_profile():
            yp_ne = _yosys_equiv(sv_var_rev, "ce_var_rev", sv_var_lhs, "ce_var_lhs")
            self.assertNotEqual(yp_ne.returncode, 0, "Expected loop-varying LHS to NOT be equivalent to rev_overwrite")

        counterexamples = {
            "var_lhs": sv_var_lhs,
            "payload_carry": (
                "module ce_carry(input logic [3:0] m, input logic [3:0] d, output logic hit, output logic [3:0] acc);\n"
                "  integer i;\n"
                "  always_comb begin\n"
                "    hit = 1'b0;\n"
                "    acc = 4'd0;\n"
                "    for (i = 0; i < 4; i = i + 1) begin\n"
                "      if (!hit && m[i]) begin\n"
                "        hit = 1'b1;\n"
                "        acc = acc + d[i];\n"
                "      end\n"
                "    end\n"
                "  end\n"
                "endmodule\n"
            ),
            "bitwise_not_2b": (
                "module ce_bnot(input logic [3:0] m, output logic [1:0] f, output logic [1:0] idx);\n"
                "  integer i;\n"
                "  always_comb begin\n"
                "    f = 2'd0;\n"
                "    idx = 2'd0;\n"
                "    for (i = 0; i < 4; i = i + 1) begin\n"
                "      if (~f && m[i]) begin\n"
                "        f = 2'd1;\n"
                "        idx = i[1:0];\n"
                "      end\n"
                "    end\n"
                "  end\n"
                "endmodule\n"
            ),
            "bitwise_and_multibit": (
                "module ce_band(input logic [1:0] p, output logic f, output logic [1:0] idx);\n"
                "  integer i;\n"
                "  always_comb begin\n"
                "    f = 1'b0;\n"
                "    idx = 2'd0;\n"
                "    for (i = 0; i < 4; i = i + 1) begin\n"
                "      if (!f & p) begin\n"
                "        f = 1'b1;\n"
                "        idx = i[1:0];\n"
                "      end\n"
                "    end\n"
                "  end\n"
                "endmodule\n"
            ),
            "input_flag": (
                "module ce_inflag(input logic flag_in, input logic [3:0] m, output logic [1:0] idx);\n"
                "  integer i;\n"
                "  always_comb begin\n"
                "    idx = 2'd0;\n"
                "    for (i = 0; i < 4; i = i + 1) begin\n"
                "      if (!flag_in && m[i]) begin\n"
                "        idx = i[1:0];\n"
                "      end\n"
                "    end\n"
                "  end\n"
                "endmodule\n"
            ),
            "dual_grant": (
                "module ce_dual(input logic [3:0] req, output logic g0, g1, output logic [1:0] i0, i1);\n"
                "  integer i;\n"
                "  always_comb begin\n"
                "    g0 = 1'b0; g1 = 1'b0; i0 = 2'd0; i1 = 2'd0;\n"
                "    for (i = 0; i < 4; i = i + 1) begin\n"
                "      if (!g0 && req[i]) begin\n"
                "        g0 = 1'b1; i0 = i[1:0];\n"
                "      end else if (!g1 && req[i]) begin\n"
                "        g1 = 1'b1; i1 = i[1:0];\n"
                "      end\n"
                "    end\n"
                "  end\n"
                "endmodule\n"
            ),
            "dyn_scatter": (
                "module ce_scat(input logic [3:0] m, input logic [3:0] d, output logic [3:0] dst);\n"
                "  integer i;\n"
                "  logic [1:0] wr;\n"
                "  logic hit;\n"
                "  always_comb begin\n"
                "    hit = 1'b0; wr = 2'd0; dst = 4'd0;\n"
                "    for (i = 0; i < 4; i = i + 1) begin\n"
                "      if (!hit && m[i]) begin\n"
                "        hit = 1'b1;\n"
                "        dst[wr] = d[i];\n"
                "        wr = wr + 2'd1;\n"
                "      end\n"
                "    end\n"
                "  end\n"
                "endmodule\n"
            ),
            "cond_init_flag": (
                "module ce_cinit(input logic c, input logic [3:0] m, output logic hit, output logic [1:0] idx);\n"
                "  integer i;\n"
                "  always_comb begin\n"
                "    hit = 1'b0;\n"
                "    if (c) hit = 1'b1;\n"
                "    idx = 2'd0;\n"
                "    for (i = 0; i < 4; i = i + 1) begin\n"
                "      if (!hit && m[i]) begin\n"
                "        hit = 1'b1;\n"
                "        idx = i[1:0];\n"
                "      end\n"
                "    end\n"
                "  end\n"
                "endmodule\n"
            ),
        }
        for name, sv in counterexamples.items():
            # For cond_init_flag, verify via full LDE / non-const local_map representation too.
            if name == "cond_init_flag":
                fake_lmap = {"hit": {"kind": "ArtificialMux", "branches": [], "selects": []}}
                sm = pyslang.SourceManager()
                buf = sm.assignText(f"{name}.sv", sv)
                tree = pyslang.syntax.SyntaxTree.fromBuffers([buf], sm)
                mj = json.loads(tree.root.to_json())
                stk = [mj]
                fnode = None
                while stk:
                    cur = stk.pop()
                    if isinstance(cur, dict):
                        if cur.get("kind") == "ForLoopStatement":
                            fnode = cur
                            break
                        stk.extend(cur.values())
                    elif isinstance(cur, list):
                        stk.extend(cur)
                self.assertIsNotNone(fnode)
                self.assertIsNone(ast_extract._detect_sticky_first_hit_for(fnode, fake_lmap, "i"))
                continue
            res = _extract_sticky_from_sv(sv, f"ce_{name}")
            self.assertEqual(res, [None], f"Counterexample {name} was NOT rejected: {res}")

    def test_05_wave4b_r2_note_hardening(self):
        # R2 NOTE-1: ux_cli _short_err extracts [ERROR]/[featab] from stdout even when stderr has warnings.
        with tempfile.TemporaryDirectory(prefix="lde_p5c_n1_") as td:
            rtl_p = os.path.join(td, "t.sv")
            sta_p = os.path.join(td, "t.rpt")
            with open(rtl_p, "w", encoding="ascii", newline="\n") as fh:
                fh.write("module t(input logic clk, a, output logic q); always_ff @(posedge clk) q <= a; endmodule\n")
            with open(sta_p, "w", encoding="ascii", newline="\n") as fh:
                fh.write(
                    "Startpoint: a\nEndpoint: q_reg\nPath Group: reg2reg\nPath Type: max\n"
                    "data arrival time 0.1\ndata required time 1.0\nslack (MET) 0.9\n"
                )
            fake_proc = types.SimpleNamespace(
                returncode=1,
                stderr="benign warning on stderr",
                stdout="15:00:00 [INFO] init\n15:00:00 [ERROR] [featab] boom detail\n",
            )
            with mock.patch.object(ux_cli, "_run_lde_subprocess", return_value=fake_proc):
                with self.assertRaises(ValueError) as cm:
                    ux_cli._cmd_sta(["--sta-report", sta_p, "--live", "--top", "t", "--rtl-files", rtl_p, "--json"])
            self.assertIn("[featab] boom detail", str(cm.exception))

        # R2 NOTE-2: FileExistsError on os.mkdir must NOT delete a pre-existing directory.
        with tempfile.TemporaryDirectory(prefix="lde_p5c_n2_") as td:
            sentinel = os.path.join(td, "keep_me")
            os.mkdir(sentinel)
            with mock.patch.object(parallel_fork.tempfile, "gettempdir", return_value=td):
                with mock.patch.object(parallel_fork.os, "mkdir", side_effect=FileExistsError("exists")):
                    with self.assertRaises(FileExistsError):
                        parallel_fork.run_fork_workers(["a", "b"], 2, lambda ch: {}, max_chunk_size=1)
            self.assertTrue(os.path.isdir(sentinel))

        # R2 NOTE-3: _install_pdeathsig sets libc.prctl.argtypes and restype explicitly.
        if sys.platform.startswith("linux"):
            fake_prctl = mock.Mock(return_value=0)
            fake_libc = types.SimpleNamespace(prctl=fake_prctl)
            with mock.patch.object(parallel_fork.ctypes, "CDLL", return_value=fake_libc):
                parallel_fork._install_pdeathsig(os.getppid())
            self.assertEqual(len(fake_prctl.argtypes), 5)
            self.assertIs(fake_prctl.restype, parallel_fork.ctypes.c_int)

        # R2 NOTE-4: cli.py base:N merge requires explicit ':' separator.
        with open(os.path.join(SRC, "cli.py"), "r", encoding="ascii") as fh:
            cli_src = fh.read()
        self.assertIn('_e.rpartition(":")[1] == ":"', cli_src)
        self.assertIn('_e.rpartition(":")[0] == _base', cli_src)

    def test_06_verifier_round1_keep_regressions(self):
        # KEEP-1: side-effecting expressions in rhs/inner_pred must be rejected.
        keep1_cases = {
            "rhs_compound_add": (
                "module k1_add(input logic [3:0] m, input logic [3:0] d, output logic hit, output logic [3:0] out);\n"
                "  integer i; logic [3:0] acc;\n"
                "  always_comb begin\n"
                "    hit = 1'b0; out = 4'd0; acc = 4'd0;\n"
                "    for (i = 0; i < 4; i = i + 1) begin\n"
                "      if (!hit && m[i]) begin hit = 1'b1; out = (acc += {3'd0, d[i]}); end\n"
                "    end\n"
                "  end\n"
                "endmodule\n"
            ),
            "rhs_nested_assign": (
                "module k1_nas(input logic [3:0] m, input logic [3:0] d, output logic hit, output logic [3:0] out);\n"
                "  integer i; logic [3:0] acc;\n"
                "  always_comb begin\n"
                "    hit = 1'b0; out = 4'd0; acc = 4'd0;\n"
                "    for (i = 0; i < 4; i = i + 1) begin\n"
                "      if (!hit && m[i]) begin hit = 1'b1; out = (acc = acc + {3'd0, d[i]}); end\n"
                "    end\n"
                "  end\n"
                "endmodule\n"
            ),
            "pred_assign": (
                "module k1_pa(input logic [3:0] m, output logic hit, output logic [1:0] idx);\n"
                "  integer i, x;\n"
                "  always_comb begin\n"
                "    hit = 1'b0; idx = 2'd0; x = 0;\n"
                "    for (i = 0; i < 4; i = i + 1) begin\n"
                "      if (!hit && ((x = x + 1) < 2) && m[i]) begin hit = 1'b1; idx = i[1:0]; end\n"
                "    end\n"
                "  end\n"
                "endmodule\n"
            ),
            "pred_postinc": (
                "module k1_pi(input logic [3:0] m, output logic hit, output logic [1:0] idx);\n"
                "  integer i, cnt;\n"
                "  always_comb begin\n"
                "    hit = 1'b0; idx = 2'd0; cnt = 0;\n"
                "    for (i = 0; i < 4; i = i + 1) begin\n"
                "      if (!hit && (cnt++ < 2) && m[i]) begin hit = 1'b1; idx = i[1:0]; end\n"
                "    end\n"
                "  end\n"
                "endmodule\n"
            ),
        }
        for name, sv in keep1_cases.items():
            res = _extract_sticky_from_sv(sv, name)
            self.assertEqual(res, [None], f"KEEP-1 {name} was not rejected: {res}")

        # KEEP-2 & NOTE-2: malformed for-headers and empty-step must be rejected.
        keep2_cases = {
            "multi_init_clobber": (
                "module k2_mi(input logic [3:0] m, output logic hit, output logic [1:0] idx);\n"
                "  integer i;\n"
                "  always_comb begin\n"
                "    hit = 1'b0; idx = 2'd0;\n"
                "    for (i = 0, hit = 1'b1; i < 4; i = i + 1) begin\n"
                "      if (!hit && m[i]) begin hit = 1'b1; idx = i[1:0]; end\n"
                "    end\n"
                "  end\n"
                "endmodule\n"
            ),
            "multi_init_shadow": (
                "module k2_ms(input logic [3:0] m, output logic hit, output logic [1:0] idx);\n"
                "  always_comb begin\n"
                "    hit = 1'b0; idx = 2'd0;\n"
                "    for (int i = 0, hit = 1; i < 4; i = i + 1) begin\n"
                "      if (!hit && m[i]) begin hit = 1'b1; idx = i[1:0]; end\n"
                "    end\n"
                "  end\n"
                "endmodule\n"
            ),
            "multi_step_reset": (
                "module k2_sr(input logic [3:0] m, output logic hit, output logic [1:0] idx);\n"
                "  integer i;\n"
                "  always_comb begin\n"
                "    hit = 1'b0; idx = 2'd0;\n"
                "    for (i = 0; i < 4; i = i + 1, hit = 1'b0) begin\n"
                "      if (!hit && m[i]) begin hit = 1'b1; idx = i[1:0]; end\n"
                "    end\n"
                "  end\n"
                "endmodule\n"
            ),
            "foreign_stop_expr": (
                "module k2_fs(input logic [3:0] m, output logic hit, output logic [1:0] idx);\n"
                "  integer i, j;\n"
                "  always_comb begin\n"
                "    hit = 1'b0; idx = 2'd0; j = 10;\n"
                "    for (i = 0; j < 4; i = i + 1) begin\n"
                "      if (!hit && m[i]) begin hit = 1'b1; idx = i[1:0]; end\n"
                "    end\n"
                "  end\n"
                "endmodule\n"
            ),
            "empty_step": (
                "module k2_es(input logic [3:0] m, output logic hit, output logic [1:0] idx);\n"
                "  integer i;\n"
                "  always_comb begin\n"
                "    hit = 1'b0; idx = 2'd0;\n"
                "    for (i = 0; i < 4;) begin\n"
                "      if (!hit && m[i]) begin hit = 1'b1; idx = i[1:0]; end\n"
                "    end\n"
                "  end\n"
                "endmodule\n"
            ),
        }
        for name, sv in keep2_cases.items():
            res = _extract_sticky_from_sv(sv, name)
            self.assertEqual(res, [None], f"KEEP-2 {name} was not rejected: {res}")

        # KEEP-3: multi-condition &&& predicate must be rejected.
        sv_triple = (
            "module k3_ta(input logic [3:0] m, input logic en, output logic hit, output logic [1:0] idx);\n"
            "  integer i;\n"
            "  always_comb begin\n"
            "    hit = 1'b0; idx = 2'd0;\n"
            "    for (i = 0; i < 4; i = i + 1) begin\n"
            "      if (!hit && m[i] &&& en) begin hit = 1'b1; idx = i[1:0]; end\n"
            "    end\n"
            "  end\n"
            "endmodule\n"
        )
        self.assertEqual(_extract_sticky_from_sv(sv_triple, "k3_ta"), [None])

        # NOTE-1: 18-arm if/else-if/else chain inside SV function must retain all 18 arms.
        arms = ["      if (s == 5'd0) r = x[0];"]
        for k in range(1, 17):
            arms.append(f"      else if (s == 5'd{k}) r = x[{k}];")
        arms.append("      else r = x[17];")
        sv_18 = (
            "module n1_18(input logic [4:0] s, input logic [7:0] x [0:17], output logic [7:0] y);\n"
            "  function automatic [7:0] f18(input [4:0] s);\n"
            "    reg [7:0] r;\n"
            "    begin\n"
            + "\n".join(arms)
            + "\n      f18 = r;\n"
            "    end\n"
            "  endfunction\n"
            "  assign y = f18(s);\n"
            "endmodule\n"
        )
        rep18 = _run_lde_json(sv_18, "n1_18", terminal_only=False)
        ops18 = [st.get("operator", "") for st in rep18["paths"][0]["stages"]]
        self.assertTrue(any("18:1" in op for op in ops18), f"Expected 18:1 mux, got stages: {ops18}")

        # Round 2 KEEP-1: matchesClause (Shape A, Shape B, tagged union) must be rejected.
        matches_cases = {
            "matches_shape_b": (
                "module r2_mb(input logic [3:0] a, output logic h, output logic [1:0] idx);\n"
                "  integer i;\n"
                "  always_comb begin\n"
                "    h = 1'b0; idx = 2'd0;\n"
                "    for (i = 0; i < 4; i = i + 1)\n"
                "      if (!h)\n"
                "        if (a[i] matches 1'b0) begin h = 1'b1; idx = i[1:0]; end\n"
                "  end\n"
                "endmodule\n"
            ),
            "matches_shape_a": (
                "module r2_ma(input logic [3:0] a, output logic h, output logic [1:0] idx);\n"
                "  integer i;\n"
                "  always_comb begin\n"
                "    h = 1'b0; idx = 2'd0;\n"
                "    for (i = 0; i < 4; i = i + 1)\n"
                "      if (!h && a[i] matches 1'b0) begin h = 1'b1; idx = i[1:0]; end\n"
                "  end\n"
                "endmodule\n"
            ),
            "matches_tagged": (
                "module r2_mt(input logic [3:0] m, output logic h, output logic [1:0] idx);\n"
                "  typedef union tagged { logic [1:0] A; logic B; } u_t;\n"
                "  u_t u;\n"
                "  integer i;\n"
                "  always_comb begin\n"
                "    u = tagged A 2'd0; h = 1'b0; idx = 2'd0;\n"
                "    for (i = 0; i < 4; i = i + 1)\n"
                "      if (!h)\n"
                "        if (u matches tagged A .x) begin h = 1'b1; idx = x; end\n"
                "  end\n"
                "endmodule\n"
            ),
        }
        for name, sv in matches_cases.items():
            res = _extract_sticky_from_sv(sv, name)
            self.assertEqual(res, [None], f"Round 2 KEEP-1 {name} was not rejected: {res}")

        def _find_first_for(sv_text, fname):
            sm_ = pyslang.SourceManager()
            buf_ = sm_.assignText(fname, sv_text)
            tree_ = pyslang.syntax.SyntaxTree.fromBuffers([buf_], sm_)
            found_ = []

            def _ff(n):
                if isinstance(n, dict):
                    if n.get("kind") == "ForLoopStatement":
                        found_.append(n)
                    for vv in n.values():
                        _ff(vv)
                elif isinstance(n, list):
                    for it in n:
                        _ff(it)

            _ff(json.loads(tree_.root.to_json()))
            self.assertEqual(len(found_), 1, f"Expected 1 ForLoopStatement in {fname}")
            return found_[0]

        zero_init_map = {"h": {"kind": "IntegerLiteralExpression", "literal": {"text": "0"}}}

        # Positive control: valid sticky-flag loop MUST be accepted with zero_init_map.
        sv_valid_ctrl = (
            "module r3_pos(input logic [3:0] m, output logic h, output logic [1:0] idx);\n"
            "  integer i;\n"
            "  always_comb begin\n"
            "    h = 1'b0; idx = 2'd0;\n"
            "    for (i = 0; i < 4; i = i + 1)\n"
            "      if (!h && m[i]) begin h = 1'b1; idx = i[1:0]; end\n"
            "  end\n"
            "endmodule\n"
        )
        pos_node = _find_first_for(sv_valid_ctrl, "r3_pos.sv")
        self.assertIsNotNone(
            ast_extract._detect_sticky_first_hit_for(
                pos_node, zero_init_map, "i", active_conds=[], const_map={},
            )
        )

        # Round 2 NOTE-1: bad_step_direct rejected both by _extract_for_bounds and directly.
        sv_bad_step = (
            "module r2_bs(input logic [3:0] m, output logic h, output logic [1:0] idx);\n"
            "  integer i;\n"
            "  always_comb begin\n"
            "    h = 1'b0; idx = 2'd0;\n"
            "    for (i = 0; i < 4; i += (h = 1'b1))\n"
            "      if (!h && m[i]) begin h = 1'b1; idx = i[1:0]; end\n"
            "  end\n"
            "endmodule\n"
        )
        self.assertEqual(_extract_sticky_from_sv(sv_bad_step, "bad_step_direct"), [])
        self.assertIsNone(
            ast_extract._detect_sticky_first_hit_for(
                _find_first_for(sv_bad_step, "bad_step_direct.sv"),
                zero_init_map, "i", active_conds=[], const_map={},
            )
        )

        # Round 3 KEEP-1: side-effecting step hidden under matchesClause / untaken ternary branch.
        side_step_cases = {
            "matches_step_side": (
                "module r3_ms(input logic [3:0] m, output logic h, output logic [1:0] idx);\n"
                "  integer i;\n"
                "  always_comb begin\n"
                "    h = 1'b0; idx = 2'd0;\n"
                "    for (i = 0; i < 4; i += (1'b1 matches 1'b0 ? 1 : (h = 1'b1)))\n"
                "      if (!h && m[i]) begin h = 1'b1; idx = i[1:0]; end\n"
                "  end\n"
                "endmodule\n"
            ),
            "untaken_ternary_step_side": (
                "module r3_ut(input logic [3:0] m, output logic h, output logic [1:0] idx);\n"
                "  integer i;\n"
                "  always_comb begin\n"
                "    h = 1'b0; idx = 2'd0;\n"
                "    for (i = 0; i < 4; i += (1 ? 1 : (h = 1'b1)))\n"
                "      if (!h && m[i]) begin h = 1'b1; idx = i[1:0]; end\n"
                "  end\n"
                "endmodule\n"
            ),
            "assign_step_side": (
                "module r3_as(input logic [3:0] m, output logic h, output logic [1:0] idx);\n"
                "  integer i;\n"
                "  always_comb begin\n"
                "    h = 1'b0; idx = 2'd0;\n"
                "    for (i = 0; i < 4; i = i + (1 ? 1 : (h = 1'b1)))\n"
                "      if (!h && m[i]) begin h = 1'b1; idx = i[1:0]; end\n"
                "  end\n"
                "endmodule\n"
            ),
        }
        for name, sv in side_step_cases.items():
            expected = [] if name == "matches_step_side" else [None]
            self.assertEqual(_extract_sticky_from_sv(sv, name), expected, f"Round 3 KEEP-1 {name} not rejected")
            self.assertIsNone(
                ast_extract._detect_sticky_first_hit_for(
                    _find_first_for(sv, f"{name}.sv"),
                    zero_init_map, "i", active_conds=[], const_map={},
                ),
                f"Round 3 KEEP-1 direct {name} not rejected",
            )

        # Round 3 NOTE-B: step == 0 rejected directly (defense-in-depth).
        sv_step_zero = (
            "module r3_s0(input logic [3:0] m, output logic h, output logic [1:0] idx);\n"
            "  integer i;\n"
            "  always_comb begin\n"
            "    h = 1'b0; idx = 2'd0;\n"
            "    for (i = 0; i < 4; i += 0)\n"
            "      if (!h && m[i]) begin h = 1'b1; idx = i[1:0]; end\n"
            "  end\n"
            "endmodule\n"
        )
        self.assertEqual(_extract_sticky_from_sv(sv_step_zero, "step_zero"), [])
        self.assertIsNone(
            ast_extract._detect_sticky_first_hit_for(
                _find_first_for(sv_step_zero, "step_zero.sv"),
                zero_init_map, "i", active_conds=[], const_map={},
            )
        )

        # Positive controls: all canonical valid sticky-flag headers MUST be accepted with zero_init_map.
        pos_headers = {
            "inc_post": "for (i = 0; i < 4; i++)",
            "add_assign": "for (i = 0; i < 4; i += 1)",
            "plain_add": "for (i = 0; i < 4; i = i + 1)",
            "for_var_decl": "for (int j = 0; j < 4; j++)",
        }
        for pname, hdr in pos_headers.items():
            iv = "j" if pname == "for_var_decl" else "i"
            sv_pos = (
                f"module r4_pos_{pname}(input logic [3:0] m, output logic h, output logic [1:0] idx);\n"
                "  integer i;\n"
                "  always_comb begin\n"
                "    h = 1'b0; idx = 2'd0;\n"
                f"    {hdr}\n"
                f"      if (!h && m[{iv}]) begin h = 1'b1; idx = {iv}[1:0]; end\n"
                "  end\n"
                "endmodule\n"
            )
            self.assertIsNotNone(
                ast_extract._detect_sticky_first_hit_for(
                    _find_first_for(sv_pos, f"r4_pos_{pname}.sv"),
                    zero_init_map, iv, active_conds=[], const_map={},
                ),
                f"Positive control {pname} rejected",
            )

        def _assert_zero_comp_errs(sv_text, fname):
            sm_ = pyslang.SourceManager()
            buf_ = sm_.assignText(fname, sv_text)
            tree_ = pyslang.syntax.SyntaxTree.fromBuffers([buf_], sm_)
            comp_ = pyslang.ast.Compilation()
            comp_.addSyntaxTree(tree_)
            errs_ = [str(d) for d in comp_.getAllDiagnostics() if d.isError()]
            self.assertEqual(errs_, [], f"Unexpected compile errors in {fname}: {errs_}")

        # Round 4 KEEP-1: MemberAccessExpression side-effecting step targets must be rejected.
        r4_keep1_cases = {
            "member_step_add_assign": (
                "module r4_k1a(input logic [3:0] m, output logic h, output logic [1:0] idx);\n"
                "  class C; int i; endclass\n"
                "  function automatic C foo(input logic x); C c = new(); return c; endfunction\n"
                "  integer i;\n"
                "  always_comb begin\n"
                "    h = 1'b0; idx = 2'd0;\n"
                "    for (i = 0; i < 4; foo((h = 1'b1)).i += 1)\n"
                "      if (!h && m[i]) begin h = 1'b1; idx = i[1:0]; end\n"
                "  end\n"
                "endmodule\n"
            ),
            "member_step_postinc": (
                "module r4_k1b(input logic [3:0] m, output logic h, output logic [1:0] idx);\n"
                "  class C; int i; endclass\n"
                "  function automatic C foo(input logic x); C c = new(); return c; endfunction\n"
                "  integer i;\n"
                "  always_comb begin\n"
                "    h = 1'b0; idx = 2'd0;\n"
                "    for (i = 0; i < 4; foo((h = 1'b1)).i++)\n"
                "      if (!h && m[i]) begin h = 1'b1; idx = i[1:0]; end\n"
                "  end\n"
                "endmodule\n"
            ),
        }
        for name, sv in r4_keep1_cases.items():
            _assert_zero_comp_errs(sv, f"{name}.sv")
            self.assertEqual(_extract_sticky_from_sv(sv, name), [None], f"Round 4 KEEP-1 {name} not rejected")
            self.assertIsNone(
                ast_extract._detect_sticky_first_hit_for(
                    _find_first_for(sv, f"{name}.sv"),
                    zero_init_map, "i", active_conds=[], const_map={},
                ),
                f"Round 4 KEEP-1 direct {name} not rejected",
            )

        # Round 4 NOTE-1: non-side-effecting MemberAccessExpression step targets must be rejected.
        r4_note1_cases = {
            "paren_member_add_assign": (
                "module r4_n1a(input logic [3:0] m, output logic h, output logic [1:0] idx);\n"
                "  typedef struct { int i; } s_t;\n"
                "  s_t a;\n"
                "  integer i;\n"
                "  always_comb begin\n"
                "    a.i = 0; h = 1'b0; idx = 2'd0;\n"
                "    for (i = 0; i < 4; (a).i += 1)\n"
                "      if (!h && m[i]) begin h = 1'b1; idx = i[1:0]; end\n"
                "  end\n"
                "endmodule\n"
            ),
            "paren_member_rhs_add": (
                "module r4_n1b(input logic [3:0] m, output logic h, output logic [1:0] idx);\n"
                "  typedef struct { int i; } s_t;\n"
                "  s_t a;\n"
                "  integer i;\n"
                "  always_comb begin\n"
                "    a.i = 0; h = 1'b0; idx = 2'd0;\n"
                "    for (i = 0; i < 4; i = (a).i + 1)\n"
                "      if (!h && m[i]) begin h = 1'b1; idx = i[1:0]; end\n"
                "  end\n"
                "endmodule\n"
            ),
        }
        for name, sv in r4_note1_cases.items():
            _assert_zero_comp_errs(sv, f"{name}.sv")
            self.assertEqual(_extract_sticky_from_sv(sv, name), [None], f"Round 4 NOTE-1 {name} not rejected")
            self.assertIsNone(
                ast_extract._detect_sticky_first_hit_for(
                    _find_first_for(sv, f"{name}.sv"),
                    zero_init_map, "i", active_conds=[], const_map={},
                ),
                f"Round 4 NOTE-1 direct {name} not rejected",
            )

        # Round 3 NOTE-A: const_eval.py must fail closed on ConditionalPattern with matchesClause.
        sv_match_step = (
            "module r4_na1(input logic [3:0] m, output logic h, output logic [1:0] idx);\n"
            "  integer i;\n"
            "  always_comb begin\n"
            "    h = 1'b0; idx = 2'd0;\n"
            "    for (i = 0; i < 4; i += (1'b1 matches 1'b0 ? 2 : 1))\n"
            "      if (!h && m[i]) begin h = 1'b1; idx = i[1:0]; end\n"
            "  end\n"
            "endmodule\n"
        )
        ms_for = _find_first_for(sv_match_step, "r4_na1.sv")
        self.assertIsNone(const_eval._eval_const_int(ms_for["steps"][0]["right"], {}))
        self.assertEqual(_extract_sticky_from_sv(sv_match_step, "r4_na1"), [])
        self.assertIsNone(
            ast_extract._detect_sticky_first_hit_for(
                ms_for, zero_init_map, "i", active_conds=[], const_map={},
            )
        )

        sv_match_flag = (
            "module r4_na2(input logic [3:0] m, output logic h, output logic [1:0] idx);\n"
            "  integer i;\n"
            "  always_comb begin\n"
            "    h = (1'b1 matches 1'b0 ? 1'b0 : 1'b1); idx = 2'd0;\n"
            "    for (i = 0; i < 4; i = i + 1)\n"
            "      if (!h && m[i]) begin h = 1'b1; idx = i[1:0]; end\n"
            "  end\n"
            "endmodule\n"
        )
        self.assertEqual(_extract_sticky_from_sv(sv_match_flag, "r4_na2"), [None])

        # Strict stopExpr and LHS allowlist regressions.
        sv_wild_neq = (
            "module r4_wn(input logic [3:0] m, output logic h, output logic [1:0] idx);\n"
            "  integer i;\n"
            "  always_comb begin\n"
            "    h = 1'b0; idx = 2'd0;\n"
            "    for (i = 0; i !=? 4; i++)\n"
            "      if (!h && m[i]) begin h = 1'b1; idx = i[1:0]; end\n"
            "  end\n"
            "endmodule\n"
        )
        self.assertIsNone(
            ast_extract._detect_sticky_first_hit_for(
                _find_first_for(sv_wild_neq, "r4_wn.sv"),
                zero_init_map, "i", active_conds=[], const_map={},
            )
        )

        sv_concat_lhs = (
            "module r4_cl(input logic [3:0] m, output logic h, output logic [1:0] idx);\n"
            "  integer i;\n"
            "  always_comb begin\n"
            "    h = 1'b0; idx = 2'd0;\n"
            "    for (i = 0; i < 4; i = i + 1)\n"
            "      if (!h && m[i]) begin h = 1'b1; {idx} = i[1:0]; end\n"
            "  end\n"
            "endmodule\n"
        )
        self.assertEqual(_extract_sticky_from_sv(sv_concat_lhs, "r4_cl"), [None])
        self.assertIsNone(
            ast_extract._detect_sticky_first_hit_for(
                _find_first_for(sv_concat_lhs, "r4_cl.sv"),
                zero_init_map, "i", active_conds=[], const_map={},
            )
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
