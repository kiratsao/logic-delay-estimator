#!/usr/bin/env python3
"""PR #2 Round 8 review regression suite (KEEP-25/26, KEEP-28, KEEP-29, NOTE-55)."""

import json
import os
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
TESTS = os.path.dirname(os.path.abspath(__file__))

for _p in (SRC, TESTS):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import ast_extract
import fo4_state
import pyslang


def _run_lde_json(sv_files, top, extra_args=(), env_extra=None):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r8_") as td:
        out_j = os.path.join(td, "out.json")
        cmd = [
            sys.executable, "-B", os.path.join(SRC, "lde.py"),
            "--top", top, "--no-report", "--format", "json", "-o", out_j,
        ]
        cmd.extend(extra_args)
        cmd.extend(sv_files)
        env = os.environ.copy()
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        if env_extra:
            env.update(env_extra)
        proc = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True)
        data = None
        if os.path.isfile(out_j):
            with open(out_j, "r", encoding="utf-8") as fh:
                data = json.load(fh)
        return proc, data


def _paths_by_ep(data):
    return {p["endpoint"]: p for p in (data or {}).get("paths") or []}


def _stage_ops(path_obj):
    return [str(st.get("operator", "")) for st in (path_obj or {}).get("stages") or []]


def _write_file(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    return path


class PR2ReviewRound8Test(unittest.TestCase):
    def test_01_keep25_26_unprintable_param_write_indices(self):
        # All 15 Round 8(a) unprintable index forms with folded read t[Q].
        arr_forms = [
            ("clog2", "$clog2(P)", "1 << g"),
            ("paren_sub", "(P-1)", "g + 1"),
            ("paren_mod", "(P+1)%4", "g"),
            ("paren_and", "(P+1)&3", "g"),
            ("paren_add", "(P)+1", "g"),
            ("sub_paren", "4-(P+1)", "g"),
            ("paren_shr", "(P>>1)", "g"),
            ("sized_cast", "2'(P+1)", "g"),
            ("int_cast", "int'(P)", "g"),
            ("ternary", "P==2 ? 2 : 0", "g"),
            ("concat", "{1'b1,P[0]}", "g"),
            ("unsigned_sys", "$unsigned(P)", "g"),
            ("user_fn", "idx_fn(P)", "g"),
        ]
        with tempfile.TemporaryDirectory(prefix="lde_r8_k25a_") as td:
            for tag, idx_expr, p_expr in arr_forms:
                sv = _write_file(
                    os.path.join(td, f"arr_{tag}.sv"),
                    f"module ch #(parameter int P=4, parameter int Q=2)(\n"
                    f"  input logic [31:0] a, b, d, output logic [31:0] y\n"
                    f");\n"
                    f"  function automatic int idx_fn(input int x); return x; endfunction\n"
                    f"  logic [31:0] t [4];\n"
                    f"  always_comb begin\n"
                    f"    t[0] = d; t[1] = d; t[2] = d; t[3] = d;\n"
                    f"    t[{idx_expr}] = a * b;\n"
                    f"  end\n"
                    f"  assign y = t[Q] ^ a;\n"
                    f"endmodule\n"
                    f"module top(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    f"  logic [31:0] w [3];\n"
                    f"  for (genvar g = 0; g < 3; g++) begin : G\n"
                    f"    ch #(.P({p_expr})) u(.a(a), .b(b), .d(d), .y(w[g]));\n"
                    f"  end\n"
                    f"  assign y = w[0] | w[1] | w[2];\n"
                    f"endmodule\n",
                )
                proc, data = _run_lde_json([sv], "top")
                self.assertEqual(proc.returncode, 0, (tag, proc.stderr))
                eps = _paths_by_ep(data)
                self.assertIn("top.y", eps, (tag, list(eps)))
                self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 23.6, places=2, msg=tag)

            # Part-select unprintable write indices: (P)*8 +: 8 and (P+1)*8 +: 8.
            for tag, ps_expr in (
                ("ps_p", "(P)*8 +: 8"),
                ("ps_p1", "(P+1)*8 +: 8"),
            ):
                sv = _write_file(
                    os.path.join(td, f"{tag}.sv"),
                    f"module ch #(parameter int P=1, parameter int Q=2)(\n"
                    f"  input logic [31:0] a, b, d, output logic [7:0] y\n"
                    f");\n"
                    f"  logic [31:0] v;\n"
                    f"  always_comb begin\n"
                    f"    v = d;\n"
                    f"    v[{ps_expr}] = a[7:0] * b[7:0];\n"
                    f"  end\n"
                    f"  assign y = v[Q*8 +: 8] ^ a[7:0];\n"
                    f"endmodule\n"
                    f"module top(input logic [31:0] a, b, d, output logic [7:0] y);\n"
                    f"  logic [7:0] w [2];\n"
                    f"  for (genvar g = 0; g < 2; g++) begin : G\n"
                    f"    ch #(.P(g)) u(.a, .b, .d, .y(w[g]));\n"
                    f"  end\n"
                    f"  assign y = w[0] | w[1];\n"
                    f"endmodule\n",
                )
                proc, data = _run_lde_json([sv], "top")
                self.assertEqual(proc.returncode, 0, (tag, proc.stderr))
                eps = _paths_by_ep(data)
                self.assertIn("top.y", eps, (tag, list(eps)))
                self.assertTrue(any("Mul" in op for op in _stage_ops(eps["top.y"])), (tag, eps["top.y"]))

            # Raw literal read t[2] (NOTE-46 unprintable) and output port .y(t[$clog2(P)]).
            sv_lit_port = _write_file(
                os.path.join(td, "lit_and_outp.sv"),
                "module mul_leaf(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  assign y = a * b;\n"
                "endmodule\n"
                "module ch_lit #(parameter int P=4)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  always_comb begin\n"
                "    t[0] = d; t[1] = d; t[2] = d; t[3] = d;\n"
                "    t[$clog2(P)] = a * b;\n"
                "  end\n"
                "  assign y = t[2] ^ a;\n"
                "endmodule\n"
                "module ch_outp #(parameter int P=4, parameter int Q=2)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d; assign t[1] = d; assign t[2] = d; assign t[3] = d;\n"
                "  mul_leaf u(.a, .b, .y(t[$clog2(P)]));\n"
                "  assign y = t[Q] ^ a;\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic [31:0] y_lit, y_outp);\n"
                "  logic [31:0] wl [3], wo [3];\n"
                "  for (genvar g = 0; g < 3; g++) begin : G\n"
                "    ch_lit #(.P(1 << g)) ul(.a, .b, .d, .y(wl[g]));\n"
                "    ch_outp #(.P(1 << g)) uo(.a, .b, .d, .y(wo[g]));\n"
                "  end\n"
                "  assign y_lit = wl[0] | wl[1] | wl[2];\n"
                "  assign y_outp = wo[0] | wo[1] | wo[2];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_lit_port], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y_lit"]["comb_fo4"], 23.6, places=2)
            self.assertAlmostEqual(eps["top.y_outp"]["comb_fo4"], 23.6, places=2)

            # Package and struct-array nested unprintable stripped-param write indices with raw literal read.
            sv_nested_idx = _write_file(
                os.path.join(td, "nested_idx.sv"),
                "package mypkg;\n"
                "  localparam int LUT [4] = '{0, 1, 2, 3};\n"
                "endpackage\n"
                "module ch_pkg #(parameter int P=1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] t [4];\n"
                "  always_comb begin\n"
                "    t[0] = d; t[1] = d; t[2] = d; t[3] = d;\n"
                "    t[mypkg::LUT[$clog2(P)]] = a * b;\n"
                "  end\n"
                "  assign y = t[2] ^ a;\n"
                "endmodule\n"
                "module ch_st #(parameter int P=1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  typedef struct packed { logic [3:0][1:0] arr; } s_t;\n"
                "  localparam s_t S = '{arr: {2'd3, 2'd2, 2'd1, 2'd0}};\n"
                "  logic [31:0] t [4];\n"
                "  always_comb begin\n"
                "    t[0] = d; t[1] = d; t[2] = d; t[3] = d;\n"
                "    t[S.arr[$clog2(P)]] = a * b;\n"
                "  end\n"
                "  assign y = t[2] ^ a;\n"
                "endmodule\n"
                "module ch_st_cast #(parameter int P=1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  typedef struct packed { logic [3:0][1:0] arr; } s_t;\n"
                "  localparam s_t S = '{arr: {2'd3, 2'd2, 2'd1, 2'd0}};\n"
                "  logic [31:0] t [4];\n"
                "  always_comb begin\n"
                "    t[0] = d; t[1] = d; t[2] = d; t[3] = d;\n"
                "    t[S.arr[2'(P+1)]] = a * b;\n"
                "  end\n"
                "  assign y = t[2] ^ a;\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic [31:0] y_pkg, y_st, y_sc);\n"
                "  logic [31:0] wp[3], ws[3], wsc[3];\n"
                "  for (genvar g = 0; g < 3; g++) begin : G\n"
                "    ch_pkg #(.P(1 << g)) up(.a, .b, .d, .y(wp[g]));\n"
                "    ch_st #(.P(1 << g)) us(.a, .b, .d, .y(ws[g]));\n"
                "    ch_st_cast #(.P(g)) usc(.a, .b, .d, .y(wsc[g]));\n"
                "  end\n"
                "  assign y_pkg = wp[0] | wp[1] | wp[2];\n"
                "  assign y_st = ws[0] | ws[1] | ws[2];\n"
                "  assign y_sc = wsc[0] | wsc[1] | wsc[2];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_nested_idx], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y_pkg"]["comb_fo4"], 23.6, places=2)
            self.assertAlmostEqual(eps["top.y_st"]["comb_fo4"], 23.6, places=2)
            self.assertAlmostEqual(eps["top.y_sc"]["comb_fo4"], 23.6, places=2)

            # AST helper negative controls: pkg::P, P::Q, s.P, s.P[0], and named arg label f(.P(0)) must not match P.
            neg_sv = (
                "module m;\n"
                "  always_comb begin\n"
                "    t[pkg::P] = a;\n"
                "    t[P::Q] = a;\n"
                "    t[s.P] = a;\n"
                "    t[s.P[0]] = a;\n"
                "    t[f(.P(0))] = a;\n"
                "  end\n"
                "endmodule\n"
            )
            rj = json.loads(pyslang.syntax.SyntaxTree.fromText(neg_sv).root.to_json())
            self.assertEqual(ast_extract._collect_select_ident_signals(rj, {"P"}), [])
            # Positive control: names=None still recognizes pkg::P / s.P as identifier-bearing.
            pos_sv = "module m; assign y = t[pkg::Q]; endmodule\n"
            pos_j = json.loads(pyslang.syntax.SyntaxTree.fromText(pos_sv).root.to_json())
            pos_sel = pos_j["members"][0]["assignments"][0]["right"]["selectors"][0]["selector"]["expr"]
            self.assertTrue(ast_extract._ast_expr_uses_any_ident(pos_sel, None))

    def test_02_keep25_26_folded_read_runtime_writer_note55_and_cache(self):
        with tempfile.TemporaryDirectory(prefix="lde_r8_k25b_") as td:
            sv_flat = _write_file(
                os.path.join(td, "flat.sv"),
                "module top #(parameter int Q=2)(\n"
                "  input logic [2:0] sel, input logic [31:0] a, b, d, output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [5];\n"
                "  always_comb begin\n"
                "    for (int k = 0; k < 5; k++) t[k] = d;\n"
                "    t[sel] = a * b;\n"
                "  end\n"
                "  assign y = t[Q] ^ a;\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_flat], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], 21.6, places=2)

            # Variants: hier, localparam reader, Q-1, (Q-1), port .x(t[Q]), sel+1, if(en),
            # struct matching vs disjoint field, NOTE-55 procedural localparam, and per-psig child.
            sv_var = _write_file(
                os.path.join(td, "variants.sv"),
                "module id_leaf(input logic [31:0] x, output logic [31:0] y); assign y = x; endmodule\n"
                "module ch_sel #(parameter int P=0, parameter int Q=2)(\n"
                "  input logic en, input logic [2:0] sel, input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y_h, y_lp, y_qm1, y_pqm1, y_port, y_sp1, y_if, y_n55\n"
                ");\n"
                "  localparam int L = 2;\n"
                "  logic [31:0] t1 [5], t2 [5], t3 [5], t4 [5], t5 [5];\n"
                "  always_comb begin\n"
                "    for (int k = 0; k < 5; k++) begin\n"
                "      t1[k] = d; t2[k] = d; t3[k] = d; t4[k] = d; t5[k] = d;\n"
                "    end\n"
                "    t1[sel] = a * b;\n"
                "    t2[sel + 1] = a * b;\n"
                "    if (en) t3[sel] = a * b;\n"
                "    t4[sel] = a * b;\n"
                "    begin\n"
                "      localparam int PL = 2;\n"
                "      t5[PL] = a * b;\n"
                "    end\n"
                "  end\n"
                "  logic [31:0] px;\n"
                "  id_leaf u(.x(t4[Q]), .y(px));\n"
                "  assign y_h = t1[Q] ^ a;\n"
                "  assign y_lp = t1[L] ^ a;\n"
                "  assign y_qm1 = t1[Q - 1] ^ a;\n"
                "  assign y_pqm1 = t1[(Q - 1)] ^ a;\n"
                "  assign y_port = px ^ a;\n"
                "  assign y_sp1 = t2[Q] ^ a;\n"
                "  assign y_if = t3[Q] ^ a;\n"
                "  assign y_n55 = t5[Q] ^ a;\n"
                "endmodule\n"
                "module ch_struct #(parameter int Q=2)(\n"
                "  input logic [2:0] sel, input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y_hit, y_miss\n"
                ");\n"
                "  typedef struct packed { logic [31:0] f; logic [31:0] g; } s_t;\n"
                "  s_t t [5];\n"
                "  always_comb begin\n"
                "    for (int k = 0; k < 5; k++) begin t[k].f = d; t[k].g = d; end\n"
                "    t[sel].g = a * b;\n"
                "  end\n"
                "  assign y_hit = t[Q].g ^ a;\n"
                "  assign y_miss = t[Q].f ^ a;\n"
                "endmodule\n"
                "module ch_psig #(parameter int P=0, parameter int Q=2)(\n"
                "  input logic [2:0] sel, input logic [31:0] a, b, d, output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [5];\n"
                "  if (P == 0) begin : G0\n"
                "    always_comb begin\n"
                "      for (int k = 0; k < 5; k++) t[k] = d;\n"
                "      t[sel] = a * b;\n"
                "    end\n"
                "  end else begin : G1\n"
                "    always_comb begin\n"
                "      for (int k = 0; k < 5; k++) t[k] = d;\n"
                "    end\n"
                "  end\n"
                "  assign y = t[Q] ^ a;\n"
                "endmodule\n"
                "module top(\n"
                "  input logic en, input logic [2:0] sel, input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y_h, y_lp, y_qm1, y_pqm1, y_port, y_sp1, y_if, y_n55,\n"
                "  output logic [31:0] y_sh, y_sm, y_p0, y_p1\n"
                ");\n"
                "  logic [31:0] wh[2], wl[2], wq[2], wpq[2], wpo[2], wsp[2], wif[2], wn5[2];\n"
                "  for (genvar g = 0; g < 2; g++) begin : G\n"
                "    ch_sel #(.P(g)) u(.en, .sel, .a, .b, .d,\n"
                "      .y_h(wh[g]), .y_lp(wl[g]), .y_qm1(wq[g]), .y_pqm1(wpq[g]),\n"
                "      .y_port(wpo[g]), .y_sp1(wsp[g]), .y_if(wif[g]), .y_n55(wn5[g]));\n"
                "  end\n"
                "  ch_struct us(.sel, .a, .b, .d, .y_hit(y_sh), .y_miss(y_sm));\n"
                "  ch_psig #(.P(0)) up0(.sel, .a, .b, .d, .y(y_p0));\n"
                "  ch_psig #(.P(1)) up1(.sel, .a, .b, .d, .y(y_p1));\n"
                "  assign y_h = wh[0] | wh[1];\n"
                "  assign y_lp = wl[0] | wl[1];\n"
                "  assign y_qm1 = wq[0] | wq[1];\n"
                "  assign y_pqm1 = wpq[0] | wpq[1];\n"
                "  assign y_port = wpo[0] | wpo[1];\n"
                "  assign y_sp1 = wsp[0] | wsp[1];\n"
                "  assign y_if = wif[0] | wif[1];\n"
                "  assign y_n55 = wn5[0] | wn5[1];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_var], "top", ("--max-paths", "200"))
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            for ep in ("top.y_h", "top.y_lp", "top.y_qm1", "top.y_pqm1",
                       "top.y_port", "top.y_sp1", "top.y_if", "top.y_n55"):
                self.assertAlmostEqual(eps[ep]["comb_fo4"], 22.6, places=2, msg=ep)
            self.assertAlmostEqual(eps["top.y_sh"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eps["top.y_sm"]["comb_fo4"], 1.6, places=2)
            self.assertAlmostEqual(eps["top.y_p0"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eps["top.y_p1"]["comb_fo4"], 1.6, places=2)

            # Tier-3 cache invalidation when editing runtime writer t[sel].
            cache_dir = os.path.join(td, "cache_r")
            sv_c = os.path.join(td, "cache_rt.sv")
            base_src = (
                "module top #(parameter int Q=2)(\n"
                "  input logic [2:0] sel, input logic [31:0] a, b, d, output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [5];\n"
                "  always_comb begin\n"
                "    for (int k = 0; k < 5; k++) t[k] = d;\n"
                "    t[sel] = {RHS};\n"
                "  end\n"
                "  assign y = t[Q] ^ a;\n"
                "endmodule\n"
            )
            _write_file(sv_c, base_src.replace("{RHS}", "a ^ b"))
            p1, d1 = _run_lde_json([sv_c], "top", ("--cache", cache_dir))
            self.assertEqual(p1.returncode, 0, p1.stderr)
            self.assertAlmostEqual(_paths_by_ep(d1)["top.y"]["comb_fo4"], 3.2, places=2)
            _write_file(sv_c, base_src.replace("{RHS}", "a * b"))
            pt3, dt3 = _run_lde_json([sv_c], "top", ("--cache", cache_dir))
            pcold, dcold = _run_lde_json([sv_c], "top", ("--no-cache",))
            self.assertEqual(pt3.returncode, 0, pt3.stderr)
            self.assertEqual(pcold.returncode, 0, pcold.stderr)
            self.assertAlmostEqual(_paths_by_ep(dt3)["top.y"]["comb_fo4"], 21.6, places=2)
            self.assertEqual(
                json.dumps(dt3["paths"], sort_keys=True),
                json.dumps(dcold["paths"], sort_keys=True),
            )

    def test_03_keep28_covering_loop_optional_writes_and_cache(self):
        with tempfile.TemporaryDirectory(prefix="lde_r8_k28_") as td:
            sv = _write_file(
                os.path.join(td, "keep28.sv"),
                "module r1 #(parameter int N=1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] u [4], t [4];\n"
                "  for (genvar i = 0; i < 4; i++) begin : L assign u[i] = a * b; end\n"
                "  always_comb begin\n"
                "    t = u;\n"
                "    for (int i = 0; i < N; i++) t[i] = d;\n"
                "  end\n"
                "  assign y = t[3] ^ a;\n"
                "endmodule\n"
                "module r2_sib #(parameter int N=1)(input logic [31:0] a, b, d, output logic y);\n"
                "  logic [31:0] m;\n"
                "  always_comb begin\n"
                "    m = a * b;\n"
                "    for (int i = 0; i < 8 * N; i++) m[i] = d[i];\n"
                "  end\n"
                "  assign y = m[31];\n"
                "endmodule\n"
                "module r3_mask #(parameter int N=1)(input logic [31:0] a, b, output logic y);\n"
                "  logic [31:0] m;\n"
                "  always_comb begin\n"
                "    m = a * b;\n"
                "    for (int i = 0; i < 8 * N; i++) m[i] = 1'b0;\n"
                "  end\n"
                "  assign y = m[31];\n"
                "endmodule\n"
                "module r4_if #(parameter int N=1)(input logic en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] t [4];\n"
                "  always_comb begin\n"
                "    t = '{default: a * b};\n"
                "    for (int i = 0; i < N; i++) if (en) t[i] = d;\n"
                "  end\n"
                "  assign y = t[3] ^ a;\n"
                "endmodule\n"
                "module r5_packed #(parameter int N=1)(input logic [31:0] a, b, d, output logic y);\n"
                "  logic [3:0][7:0] m;\n"
                "  always_comb begin\n"
                "    m = a * b;\n"
                "    for (int i = 0; i < N; i++) m[i] = d[7:0];\n"
                "  end\n"
                "  assign y = m[3][7];\n"
                "endmodule\n"
                "module r6_struct #(parameter int N=1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  typedef struct packed { logic [31:0] f; logic [31:0] g; } s_t;\n"
                "  s_t u [4], t [4];\n"
                "  for (genvar i = 0; i < 4; i++) begin : L assign u[i].f = a * b; assign u[i].g = d; end\n"
                "  always_comb begin\n"
                "    t = u;\n"
                "    for (int i = 0; i < N; i++) t[i].f = d;\n"
                "  end\n"
                "  assign y = t[3].f ^ a;\n"
                "endmodule\n"
                "module r7_zero #(parameter int N=1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] t [4];\n"
                "  always_comb begin\n"
                "    t = '{default: a * b};\n"
                "    for (int i = 0; i < N - 1; i++) t[i] = d;\n"
                "  end\n"
                "  assign y = t[0] ^ a;\n"
                "endmodule\n"
                "module r8_2d #(parameter int N=1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] t [2][4];\n"
                "  always_comb begin\n"
                "    t = '{default: a * b};\n"
                "    for (int r = 0; r < 2; r++)\n"
                "      for (int c = 0; c < N; c++) t[r][c] = d;\n"
                "  end\n"
                "  assign y = t[1][3] ^ a;\n"
                "endmodule\n"
                "module r9_after #(parameter int N=1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] t [4];\n"
                "  always_comb begin\n"
                "    t = '{default: a * b};\n"
                "    for (int i = 0; i < N; i++) t[i] = d;\n"
                "    t[3] = d;\n"
                "  end\n"
                "  assign y = t[3] ^ a;\n"
                "endmodule\n"
                "module r10_lg #(parameter int N=1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] t [4];\n"
                "  assign t = '{default: a * b};\n"
                "  for (genvar i = 0; i < N; i++) begin : GL assign t[i] = d; end\n"
                "  assign y = t[3] ^ a;\n"
                "endmodule\n"
                "module r11_pslice #(parameter int N=1)(input logic [31:0] a, b, d, output logic y);\n"
                "  logic [3:0][7:0] m;\n"
                "  always_comb begin\n"
                "    m = a * b;\n"
                "    for (int i = 0; i < N; i++) m[3][i] = d[i];\n"
                "  end\n"
                "  assign y = |m[3];\n"
                "endmodule\n"
                "module r12_sb_struct #(parameter int N=1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  typedef struct packed { logic [31:0] f; logic [31:0] g; } s_t;\n"
                "  s_t u [4], t [4];\n"
                "  for (genvar i = 0; i < 4; i++) begin : L assign u[i].f = a * b; assign u[i].g = d; end\n"
                "  always_comb begin\n"
                "    t = u;\n"
                "    for (int i = 0; i < N; i++) t[i] = '{f: d, g: d};\n"
                "  end\n"
                "  assign y = t[3].f ^ a;\n"
                "endmodule\n"
                "module top(\n"
                "  input logic en, input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y1, y4, y6, y7, y8, y9, y10, y12,\n"
                "  output logic y2_0, y2_1, y3_0, y3_1, y5_0, y5_1, y11_0, y11_1\n"
                ");\n"
                "  logic [31:0] w1[4], w4[4], w6[4], w7[4], w8[4], w9[4], w10[4], w12[4];\n"
                "  for (genvar g = 0; g < 4; g++) begin : G\n"
                "    r1 #(.N(g + 1)) u1(.a, .b, .d, .y(w1[g]));\n"
                "    r4_if #(.N(g + 1)) u4(.en, .a, .b, .d, .y(w4[g]));\n"
                "    r6_struct #(.N(g + 1)) u6(.a, .b, .d, .y(w6[g]));\n"
                "    r7_zero #(.N(g + 1)) u7(.a, .b, .d, .y(w7[g]));\n"
                "    r8_2d #(.N(g + 1)) u8(.a, .b, .d, .y(w8[g]));\n"
                "    r9_after #(.N(g + 1)) u9(.a, .b, .d, .y(w9[g]));\n"
                "    r10_lg #(.N(g + 1)) u10(.a, .b, .d, .y(w10[g]));\n"
                "    r12_sb_struct #(.N(g + 1)) u12(.a, .b, .d, .y(w12[g]));\n"
                "  end\n"
                "  if (1) begin : B0\n"
                "    r2_sib #(.N(1)) u2(.a, .b, .d, .y(y2_0));\n"
                "    r3_mask #(.N(1)) u3(.a, .b, .y(y3_0));\n"
                "    r5_packed #(.N(1)) u5(.a, .b, .d, .y(y5_0));\n"
                "    r11_pslice #(.N(1)) u11(.a, .b, .d, .y(y11_0));\n"
                "  end\n"
                "  if (1) begin : B1\n"
                "    r2_sib #(.N(4)) u2(.a, .b, .d, .y(y2_1));\n"
                "    r3_mask #(.N(4)) u3(.a, .b, .y(y3_1));\n"
                "    r5_packed #(.N(4)) u5(.a, .b, .d, .y(y5_1));\n"
                "    r11_pslice #(.N(8)) u11(.a, .b, .d, .y(y11_1));\n"
                "  end\n"
                "  assign y1 = w1[0] | w1[1] | w1[2] | w1[3];\n"
                "  assign y4 = w4[0] | w4[1] | w4[2] | w4[3];\n"
                "  assign y6 = w6[0] | w6[1] | w6[2] | w6[3];\n"
                "  assign y7 = w7[0] | w7[1] | w7[2] | w7[3];\n"
                "  assign y8 = w8[0] | w8[1] | w8[2] | w8[3];\n"
                "  assign y9 = w9[0] | w9[1] | w9[2] | w9[3];\n"
                "  assign y10 = w10[0] | w10[1] | w10[2] | w10[3];\n"
                "  assign y12 = w12[0] | w12[1] | w12[2] | w12[3];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv], "top", ("--max-paths", "200"), env_extra={"LDE_O1_MEMO": "0"})
            self.assertEqual(proc.returncode, 0, proc.stderr)
            proc_m1, data_m1 = _run_lde_json([sv], "top", ("--max-paths", "200"), env_extra={"LDE_O1_MEMO": "1"})
            self.assertEqual(proc_m1.returncode, 0, proc_m1.stderr)
            self.assertEqual(
                json.dumps(data["paths"], sort_keys=True),
                json.dumps(data_m1["paths"], sort_keys=True),
            )
            eps = _paths_by_ep(data)
            for ep in ("top.y1", "top.y6", "top.y7", "top.y8", "top.y10", "top.y12"):
                self.assertAlmostEqual(eps[ep]["comb_fo4"], 23.6, places=2, msg=ep)
            self.assertGreaterEqual(eps["top.y4"]["comb_fo4"], 23.6)
            self.assertAlmostEqual(eps["top.y2_0"]["comb_fo4"], 20.0, places=2)
            self.assertAlmostEqual(eps["top.y3_0"]["comb_fo4"], 20.0, places=2)
            self.assertAlmostEqual(eps["top.y5_0"]["comb_fo4"], 20.0, places=2)
            self.assertGreater(eps["top.y11_0"]["comb_fo4"], 20.0)
            # Unconditional override after loop must not over-count default a*b.
            self.assertAlmostEqual(eps["top.y9"]["comb_fo4"], 3.6, places=2)

            # Tier-3 cache invalidation when editing default base m = a ^ b -> a * b.
            cache_dir = os.path.join(td, "cache_o")
            sv_c = os.path.join(td, "cache_opt.sv")
            base_src = (
                "module ch #(parameter int N=1)(input logic [31:0] a, b, d, output logic y);\n"
                "  logic [31:0] m;\n"
                "  always_comb begin\n"
                "    m = {RHS};\n"
                "    for (int i = 0; i < 8 * N; i++) m[i] = d[i];\n"
                "  end\n"
                "  assign y = m[31];\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic y0, y1);\n"
                "  if (1) begin : B0 ch #(.N(1)) u(.a, .b, .d, .y(y0)); end\n"
                "  if (1) begin : B1 ch #(.N(4)) u(.a, .b, .d, .y(y1)); end\n"
                "endmodule\n"
            )
            _write_file(sv_c, base_src.replace("{RHS}", "a ^ b"))
            p1, d1 = _run_lde_json([sv_c], "top", ("--cache", cache_dir))
            self.assertEqual(p1.returncode, 0, p1.stderr)
            self.assertAlmostEqual(_paths_by_ep(d1)["top.y0"]["comb_fo4"], 1.6, places=2)
            _write_file(sv_c, base_src.replace("{RHS}", "a * b"))
            pt3, dt3 = _run_lde_json([sv_c], "top", ("--cache", cache_dir))
            pcold, dcold = _run_lde_json([sv_c], "top", ("--no-cache",))
            self.assertEqual(pt3.returncode, 0, pt3.stderr)
            self.assertEqual(pcold.returncode, 0, pcold.stderr)
            self.assertAlmostEqual(_paths_by_ep(dt3)["top.y0"]["comb_fo4"], 20.0, places=2)
            self.assertEqual(
                json.dumps(dt3["paths"], sort_keys=True),
                json.dumps(dcold["paths"], sort_keys=True),
            )

            # Tier-3 cache invalidation for r5_packed (Site C m[3][7] fallback).
            cache_dir_p = os.path.join(td, "cache_p")
            sv_cp = os.path.join(td, "cache_packed.sv")
            packed_src = (
                "module ch #(parameter int N=1)(input logic [31:0] a, b, d, output logic y);\n"
                "  logic [3:0][7:0] m;\n"
                "  always_comb begin\n"
                "    m = {RHS};\n"
                "    for (int i = 0; i < N; i++) m[i] = d[7:0];\n"
                "  end\n"
                "  assign y = m[3][7];\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic y0, y1);\n"
                "  if (1) begin : B0 ch #(.N(1)) u(.a, .b, .d, .y(y0)); end\n"
                "  if (1) begin : B1 ch #(.N(4)) u(.a, .b, .d, .y(y1)); end\n"
                "endmodule\n"
            )
            _write_file(sv_cp, packed_src.replace("{RHS}", "a ^ b"))
            pp1, dp1 = _run_lde_json([sv_cp], "top", ("--cache", cache_dir_p))
            self.assertEqual(pp1.returncode, 0, pp1.stderr)
            self.assertAlmostEqual(_paths_by_ep(dp1)["top.y0"]["comb_fo4"], 1.6, places=2)
            _write_file(sv_cp, packed_src.replace("{RHS}", "a * b"))
            ppt3, dpt3 = _run_lde_json([sv_cp], "top", ("--cache", cache_dir_p))
            ppcold, dpcold = _run_lde_json([sv_cp], "top", ("--no-cache",))
            self.assertEqual(ppt3.returncode, 0, ppt3.stderr)
            self.assertEqual(ppcold.returncode, 0, ppcold.stderr)
            self.assertAlmostEqual(_paths_by_ep(dpt3)["top.y0"]["comb_fo4"], 20.0, places=2)
            self.assertEqual(
                json.dumps(dpt3["paths"], sort_keys=True),
                json.dumps(dpcold["paths"], sort_keys=True),
            )

    def test_04_keep29_function_body_param_and_unres_loops(self):
        with tempfile.TemporaryDirectory(prefix="lde_r8_k29_") as td:
            # N=1 -> 10.0, N=4 -> 16.0.
            for n_val, exp_fo4 in ((1, 10.0), (4, 16.0)):
                sv = _write_file(
                    os.path.join(td, f"fn_n{n_val}.sv"),
                    f"module top #(parameter int N={n_val})(\n"
                    f"  input logic [31:0] a, d, output logic [31:0] y\n"
                    f");\n"
                    f"  function automatic logic [31:0] f(input logic [31:0] x, z);\n"
                    f"    f = x;\n"
                    f"    for (int i = 0; i < N; i++) f = f + z;\n"
                    f"  endfunction\n"
                    f"  assign y = f(a, d);\n"
                    f"endmodule\n",
                )
                proc, data = _run_lde_json([sv], "top")
                self.assertEqual(proc.returncode, 0, proc.stderr)
                eps = _paths_by_ep(data)
                self.assertIn("top.y", eps)
                self.assertAlmostEqual(eps["top.y"]["comb_fo4"], exp_fo4, places=2)

            # Divergent instances (per-psig and collapsed sibling), default-then-override,
            # function-local localparam, formal-arg shadowing, package function isolation,
            # compound assign +=, and unresolvable bound single-walk fallback.
            sv_mix = _write_file(
                os.path.join(td, "fn_mix.sv"),
                "package my_pkg;\n"
                "  localparam int N = 1;\n"
                "  function automatic logic [31:0] pf(input logic [31:0] x, z);\n"
                "    pf = x;\n"
                "    for (int i = 0; i < N; i++) pf = pf + z;\n"
                "  endfunction\n"
                "endpackage\n"
                "module ch_div #(parameter int N=1)(input logic [31:0] a, d, output logic [31:0] y);\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, z);\n"
                "    f = x;\n"
                "    for (int i = 0; i < N; i++) f = f + z;\n"
                "  endfunction\n"
                "  assign y = f(a, d);\n"
                "endmodule\n"
                "module ch_ovr #(parameter int N=1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, w, z);\n"
                "    f = x * w;\n"
                "    for (int i = 0; i < N - 1; i++) f = z;\n"
                "  endfunction\n"
                "  assign y = f(a, b, d);\n"
                "endmodule\n"
                "module top #(parameter int N=4)(\n"
                "  input logic [3:0] lim, input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y0, y1, y_col, y_ovr, y_lp, y_sh, y_pkg, y_cmp, y_uadd, y_uovr\n"
                ");\n"
                "  ch_div #(.N(4)) u0(.a, .d, .y(y0));\n"
                "  ch_div #(.N(1)) u1(.a, .d, .y(y1));\n"
                "  logic [31:0] wc [2], wo [2];\n"
                "  for (genvar g = 0; g < 2; g++) begin : G\n"
                "    ch_div #(.N(g ? 4 : 1)) uc(.a, .d, .y(wc[g]));\n"
                "    ch_ovr #(.N(g + 1)) uo(.a, .b, .d, .y(wo[g]));\n"
                "  end\n"
                "  assign y_col = wc[0] | wc[1];\n"
                "  assign y_ovr = wo[0] | wo[1];\n"
                "  function automatic logic [31:0] f_lp(input logic [31:0] x, z);\n"
                "    localparam int M = 2;\n"
                "    f_lp = x;\n"
                "    for (int i = 0; i < M; i++) f_lp = f_lp + z;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_sh(input int N, input logic [31:0] x, z);\n"
                "    f_sh = x;\n"
                "    for (int i = 0; i < N; i++) f_sh = f_sh + z;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_cmp(input logic [31:0] x, z);\n"
                "    f_cmp = x;\n"
                "    for (int i = 0; i < N; i++) f_cmp += z;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_uadd(input logic [3:0] k, input logic [31:0] x, z);\n"
                "    f_uadd = x;\n"
                "    for (int i = 0; i < k; i++) f_uadd = f_uadd + z;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_uovr(input logic [3:0] k, input logic [31:0] x, w, z);\n"
                "    f_uovr = x * w;\n"
                "    for (int i = 0; i < k; i++) f_uovr = z;\n"
                "  endfunction\n"
                "  assign y_lp = f_lp(a, d);\n"
                "  assign y_sh = f_sh(2, a, d);\n"
                "  assign y_pkg = my_pkg::pf(a, d);\n"
                "  assign y_cmp = f_cmp(a, d);\n"
                "  assign y_uadd = f_uadd(lim, a, d);\n"
                "  assign y_uovr = f_uovr(lim, a, b, d);\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_mix], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y0"]["comb_fo4"], 16.0, places=2)
            self.assertAlmostEqual(eps["top.y1"]["comb_fo4"], 10.0, places=2)
            self.assertAlmostEqual(eps["top.y_col"]["comb_fo4"], 17.0, places=2)
            self.assertAlmostEqual(eps["top.y_ovr"]["comb_fo4"], 21.0, places=2)
            self.assertAlmostEqual(eps["top.y_lp"]["comb_fo4"], 12.0, places=2)
            self.assertAlmostEqual(eps["top.y_sh"]["comb_fo4"], 12.0, places=2)
            self.assertAlmostEqual(eps["top.y_pkg"]["comb_fo4"], 10.0, places=2)
            self.assertAlmostEqual(eps["top.y_cmp"]["comb_fo4"], 16.0, places=2)
            self.assertAlmostEqual(eps["top.y_uadd"]["comb_fo4"], 10.0, places=2)
            self.assertAlmostEqual(eps["top.y_uovr"]["comb_fo4"], 20.0, places=2)
            self.assertIn("conservative single walk", proc.stdout)

    def test_05_determinism_sharding_and_state_hygiene(self):
        capturable = set(fo4_state._shard_capturable())
        for name in (
            "_FOLDED_READS_OUT",
            "_SIGMAP_FOLDED_READS",
            "_OPT_WRITE_OUT",
            "_OPTIONAL_WRITE_DEPTH",
            "_SIGMAP_OPT_WRITES",
        ):
            self.assertNotIn(name, capturable, name)

        with tempfile.TemporaryDirectory(prefix="lde_r8_det_") as td:
            sv = _write_file(
                os.path.join(td, "det.sv"),
                "module ch #(parameter int P=4, parameter int Q=2, parameter int N=1)(\n"
                "  input logic [2:0] sel, input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y1, y2, y3\n"
                ");\n"
                "  logic [31:0] t [4], u [4], v [4];\n"
                "  for (genvar i = 0; i < 4; i++) begin : L assign u[i] = a * b; end\n"
                "  always_comb begin\n"
                "    t[0] = d; t[1] = d; t[2] = d; t[3] = d;\n"
                "    t[$clog2(P)] = a * b;\n"
                "    v = u;\n"
                "    for (int i = 0; i < N; i++) v[i] = d;\n"
                "  end\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, z);\n"
                "    f = x;\n"
                "    for (int i = 0; i < N; i++) f = f + z;\n"
                "  endfunction\n"
                "  assign y1 = t[Q] ^ a;\n"
                "  assign y2 = v[3] ^ a;\n"
                "  assign y3 = f(a, d);\n"
                "endmodule\n"
                "module top(input logic [2:0] sel, input logic [31:0] a, b, d, output logic [31:0] y1, y2, y3);\n"
                "  logic [31:0] w1[3], w2[3], w3[3];\n"
                "  for (genvar g = 0; g < 3; g++) begin : G\n"
                "    ch #(.P(1 << g), .N(g + 1)) u(.sel, .a, .b, .d, .y1(w1[g]), .y2(w2[g]), .y3(w3[g]));\n"
                "  end\n"
                "  assign y1 = w1[0] | w1[1] | w1[2];\n"
                "  assign y2 = w2[0] | w2[1] | w2[2];\n"
                "  assign y3 = w3[0] | w3[1] | w3[2];\n"
                "endmodule\n",
            )
            p_ref, d_ref = _run_lde_json([sv], "top", ("--workers", "1"), {"PYTHONHASHSEED": "0"})
            self.assertEqual(p_ref.returncode, 0, p_ref.stderr)
            ref = json.dumps(d_ref["paths"], sort_keys=True)
            for args, env_ex in (
                (("--workers", "2"), {"PYTHONHASHSEED": "1"}),
                (("--workers", "4"), {"PYTHONHASHSEED": "0"}),
                (("--workers", "1"), {"LDE_O1_MEMO": "0"}),
                (("--workers", "1"), {"LDE_O1_MEMO": "1"}),
            ):
                p_r, d_r = _run_lde_json([sv], "top", args, env_ex)
                self.assertEqual(p_r.returncode, 0, p_r.stderr)
                self.assertEqual(ref, json.dumps(d_r["paths"], sort_keys=True), (args, env_ex))


if __name__ == "__main__":
    unittest.main()
