#!/usr/bin/env python3
"""PR #2 Round 3 review regression suite (KEEP-19/20/21, NOTE-26)."""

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
import const_eval
import pyslang


def _run_lde_json(sv_files, top, extra_args=()):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r3_") as td:
        out_j = os.path.join(td, "out.json")
        cmd = [
            sys.executable, "-B", os.path.join(SRC, "lde.py"),
            "--top", top, "--no-report", "--format", "json", "-o", out_j,
        ]
        cmd.extend(extra_args)
        cmd.extend(sv_files)
        env = os.environ.copy()
        env["PYTHONDONTWRITEBYTECODE"] = "1"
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


class PR2ReviewRound3Test(unittest.TestCase):
    def test_01_keep19_non_int_loop_var_array_and_part_select(self):
        with tempfile.TemporaryDirectory(prefix="lde_r3_k19_") as td:
            sv_a = _write_file(
                os.path.join(td, "k19a.sv"),
                "module top(input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4], output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  always_comb begin\n"
                "    for (int unsigned i = 0; i < 4; i++) begin\n"
                "      t[i] = d[i];\n"
                "      if (en[i]) t[i] = a * b;\n"
                "    end\n"
                "    y = t[0] + t[3];\n"
                "  end\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_a], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertFalse(any("32'd" in k for k in eps), list(eps))
            self.assertIn("top.y", eps)
            self.assertGreaterEqual(eps["top.y"]["comb_fo4"], 30.0)
            self.assertTrue(any("Mul" in op for op in _stage_ops(eps["top.y"])), _stage_ops(eps["top.y"]))

            sv_b = _write_file(
                os.path.join(td, "k19b.sv"),
                "module top(input logic [7:0] en, input logic [31:0] a, input logic [31:0] b[8], output logic [31:0] y);\n"
                "  logic [31:0] u[9];\n"
                "  always_comb begin\n"
                "    u[0] = a;\n"
                "    for (int unsigned i = 0; i < 8; i++)\n"
                "      if (en[i]) u[i + 1] = u[i] + b[i];\n"
                "      else u[i + 1] = u[i];\n"
                "  end\n"
                "  assign y = u[8];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_b], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertFalse(any("32'd" in k for k in eps), list(eps))
            self.assertIn("top.y", eps)
            self.assertGreaterEqual(eps["top.y"]["comb_fo4"], 80.0)

            sv_c = _write_file(
                os.path.join(td, "k19c.sv"),
                "module top(input logic clk, input logic [31:0] a, b, output logic [31:0] q, output logic [31:0] r);\n"
                "  always_ff @(posedge clk) begin\n"
                "    for (int unsigned i = 0; i < 2; i++) begin\n"
                "      q[i * 8 +: 8] <= a[i * 8 +: 8] + b[i * 8 +: 8];\n"
                "      r[i * 8 + 7 -: 8] <= a[i * 8 + 7 -: 8] + b[i * 8 + 7 -: 8];\n"
                "    end\n"
                "  end\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_c], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertFalse(any("32'd" in k for k in eps), list(eps))
            for expected in ("top.q[0+:8]_dpin", "top.q[8+:8]_dpin", "top.r[7-:8]_dpin", "top.r[15-:8]_dpin"):
                self.assertIn(expected, eps, list(eps))

            sv_types = _write_file(
                os.path.join(td, "k19_types_shadow.sv"),
                "module top #(parameter int OFFSET = 3) (\n"
                "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                "  output logic [31:0] y, output logic [31:0] ys, output logic [31:0] yl\n"
                ");\n"
                "  logic [31:0] t[4];\n"
                "  logic [31:0] s[4];\n"
                "  logic [31:0] lv[4];\n"
                "  always_comb begin\n"
                "    for (byte i = 0; i < 1; i++) begin\n"
                "      t[i + OFFSET] = d[i];\n"
                "      if (en[i]) t[i + OFFSET] = a * b;\n"
                "    end\n"
                "    y = t[3];\n"
                "  end\n"
                "  always_comb begin\n"
                "    for (logic [3:0] k = 0; k < 2; k++) begin\n"
                "      lv[k] = d[k];\n"
                "      if (en[k]) lv[k] = a * b;\n"
                "    end\n"
                "    yl = lv[0] + lv[1];\n"
                "  end\n"
                "  always_comb begin\n"
                "    for (int m = 0; m < 2; m++) s[m] = d[m];\n"
                "    for (int OFFSET = 0; OFFSET < 2; OFFSET++) begin\n"
                "      if (en[OFFSET]) s[OFFSET] = a * b;\n"
                "    end\n"
                "    ys = s[0] + s[1];\n"
                "  end\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_types], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertFalse(any("8'sd" in k or "4'd" in k for k in eps), list(eps))
            for ep, min_fo4 in (("top.y", 20.0), ("top.yl", 30.0), ("top.ys", 30.0)):
                self.assertIn(ep, eps, list(eps))
                self.assertGreaterEqual(eps[ep]["comb_fo4"], min_fo4, ep)
                self.assertTrue(any("Mul" in op for op in _stage_ops(eps[ep])), (ep, _stage_ops(eps[ep])))

            # Positive KEEP-4 control: typed loop var keeps unsigned behavior in non-select condition.
            sv_k4 = _write_file(
                os.path.join(td, "k19_k4_ctrl.sv"),
                "module top(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  always_comb begin\n"
                "    y = a;\n"
                "    for (int unsigned i = 0; i < 1; i++)\n"
                "      if (i - 1 > 0) y = a * b;\n"
                "  end\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_k4], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertIn("top.y", eps)
            self.assertGreaterEqual(eps["top.y"]["comb_fo4"], 20.0)
            self.assertTrue(any("Mul" in op for op in _stage_ops(eps["top.y"])), _stage_ops(eps["top.y"]))

            # Verifier R1 shadowing regressions: locals/localparams in if/else blocks and
            # non-IntType locals declared before if/loop must never mis-fold to outer param OFFSET=3.
            shadow_cases = [
                (
                    "sh_if_int.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y1, y3);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    for (int i = 0; i < 1; i++) begin\n"
                    "      if (en[i]) begin\n"
                    "        int OFFSET = 1;\n"
                    "        t[OFFSET] = a * b;\n"
                    "      end\n"
                    "    end\n"
                    "    y1 = t[1]; y3 = t[3];\n"
                    "  end\n"
                    "endmodule\n",
                ),
                (
                    "sh_if_lp.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y1, y3);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    for (int i = 0; i < 1; i++) begin\n"
                    "      if (en[i]) begin\n"
                    "        localparam int OFFSET = 1;\n"
                    "        t[OFFSET] = a * b;\n"
                    "      end\n"
                    "    end\n"
                    "    y1 = t[1]; y3 = t[3];\n"
                    "  end\n"
                    "endmodule\n",
                ),
                (
                    "sh_else_int.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y1, y3);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    for (int i = 0; i < 1; i++) begin\n"
                    "      if (en[i]) t[0] = d[0];\n"
                    "      else begin\n"
                    "        int OFFSET = 1;\n"
                    "        t[OFFSET] = a * b;\n"
                    "      end\n"
                    "    end\n"
                    "    y1 = t[1]; y3 = t[3];\n"
                    "  end\n"
                    "endmodule\n",
                ),
                (
                    "sh_logic_before_if.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y1, y3);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    for (int i = 0; i < 1; i++) begin\n"
                    "      logic [1:0] OFFSET = 2'd1;\n"
                    "      if (en[i]) t[OFFSET] = a * b;\n"
                    "    end\n"
                    "    y1 = t[1]; y3 = t[3];\n"
                    "  end\n"
                    "endmodule\n",
                ),
                (
                    "sh_logic_before_loop.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y1, y3);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    logic [1:0] OFFSET;\n"
                    "    OFFSET = en[1:0];\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    for (int i = 0; i < 1; i++) begin\n"
                    "      if (en[i]) t[OFFSET] = a * b;\n"
                    "    end\n"
                    "    y1 = t[1]; y3 = t[3];\n"
                    "  end\n"
                    "endmodule\n",
                ),
            ]
            for fname, src in shadow_cases:
                sv_sh = _write_file(os.path.join(td, fname), src)
                proc, data = _run_lde_json([sv_sh], "top")
                self.assertEqual(proc.returncode, 0, (fname, proc.stderr))
                eps = _paths_by_ep(data)
                self.assertEqual(eps.get("top.y3", {}).get("comb_fo4", 0.0), 0.0, (fname, eps))
                self.assertEqual(eps.get("top.t[3]", {}).get("comb_fo4", 0.0), 0.0, (fname, eps))

            # R1 #6 + R2 #1a/b + R2 #2a/b scoping regressions.
            r2_cases = [
                (
                    "r1_6_uint_if_int.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y1, y3);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    for (int unsigned i = 0; i < 1; i++) begin\n"
                    "      if (en[i]) begin\n"
                    "        int OFFSET = 1;\n"
                    "        t[i + OFFSET] = a * b;\n"
                    "      end\n"
                    "    end\n"
                    "    y1 = t[1]; y3 = t[3];\n"
                    "  end\n"
                    "endmodule\n",
                    (),
                    ("top.y3", "top.t[3]"),
                ),
                (
                    "r2_1a_nested_begin_in_for.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y1, y3);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    for (int i = 0; i < 1; i++) begin\n"
                    "      begin\n"
                    "        int OFFSET = 1;\n"
                    "        t[0] = d[OFFSET];\n"
                    "      end\n"
                    "      t[OFFSET] = a * b;\n"
                    "    end\n"
                    "    y1 = t[1]; y3 = t[3];\n"
                    "  end\n"
                    "endmodule\n",
                    ("top.y3",),
                    ("top.y1",),
                ),
                (
                    "r2_1a_nested_begin_before_for.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y1, y3);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    begin\n"
                    "      int OFFSET = 1;\n"
                    "      t[0] = d[OFFSET];\n"
                    "    end\n"
                    "    for (int i = 0; i < 1; i++) t[OFFSET] = a * b;\n"
                    "    y1 = t[1]; y3 = t[3];\n"
                    "  end\n"
                    "endmodule\n",
                    ("top.y3",),
                    ("top.y1",),
                ),
                (
                    "r2_1a_cond_true_nested_begin.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y1, y3);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    for (int i = 0; i < 1; i++) begin\n"
                    "      if (1) begin\n"
                    "        int OFFSET = 1;\n"
                    "        t[0] = d[OFFSET];\n"
                    "      end\n"
                    "      t[OFFSET] = a * b;\n"
                    "    end\n"
                    "    y1 = t[1]; y3 = t[3];\n"
                    "  end\n"
                    "endmodule\n",
                    ("top.y3",),
                    ("top.y1",),
                ),
                (
                    "r2_1a_for_nested_int.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y1, y3);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    for (int i = 0; i < 1; i++) begin\n"
                    "      int OFFSET = 1;\n"
                    "      t[0] = d[OFFSET];\n"
                    "    end\n"
                    "    t[OFFSET] = a * b;\n"
                    "    y1 = t[1]; y3 = t[3];\n"
                    "  end\n"
                    "endmodule\n",
                    ("top.y3",),
                    ("top.y1",),
                ),
                (
                    "r2_1b_outer_int_vs_inner_int.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y1, y2);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    int OFFSET = 2;\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    begin\n"
                    "      int OFFSET = 1;\n"
                    "      t[0] = d[OFFSET];\n"
                    "    end\n"
                    "    for (int i = 0; i < 1; i++) t[OFFSET] = a * b;\n"
                    "    y1 = t[1]; y2 = t[2];\n"
                    "  end\n"
                    "endmodule\n",
                    ("top.y2",),
                    ("top.y1",),
                ),
                (
                    "r2_1b_outer_int_vs_inner_logic.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y1, y2);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    int OFFSET = 2;\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    begin\n"
                    "      logic [1:0] OFFSET = 2'd1;\n"
                    "      t[0] = d[OFFSET];\n"
                    "    end\n"
                    "    for (int i = 0; i < 1; i++) t[OFFSET] = a * b;\n"
                    "    y1 = t[1]; y2 = t[2];\n"
                    "  end\n"
                    "endmodule\n",
                    ("top.y2",),
                    ("top.y1",),
                ),
                (
                    "r2_1b_reassign_ctrl.sv",
                    "module top(\n"
                    "  input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y1, y2);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    int k = 1;\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    begin k = 2; end\n"
                    "    for (int i = 0; i < 1; i++) t[k] = a * b;\n"
                    "    y1 = t[1]; y2 = t[2];\n"
                    "  end\n"
                    "endmodule\n",
                    ("top.y2",),
                    ("top.y1",),
                ),
                (
                    "r2_2a_logic_before_if_inner_for.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y1, y3);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    logic [1:0] OFFSET = 2'd1;\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    if (en[0]) begin\n"
                    "      for (int j = 0; j < 1; j++) begin\n"
                    "        t[OFFSET] = a * b;\n"
                    "      end\n"
                    "    end\n"
                    "    y1 = t[1]; y3 = t[3];\n"
                    "  end\n"
                    "endmodule\n",
                    (),
                    ("top.y3", "top.t[3]"),
                ),
                (
                    "r2_2a_int_before_if_inner_for.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y1, y3);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    int OFFSET = 1;\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    if (en[0]) begin\n"
                    "      for (int j = 0; j < 1; j++) begin\n"
                    "        t[OFFSET] = a * b;\n"
                    "      end\n"
                    "    end\n"
                    "    y1 = t[1]; y3 = t[3];\n"
                    "  end\n"
                    "endmodule\n",
                    (),
                    ("top.y3", "top.t[3]"),
                ),
                (
                    "r2_2b_logic_before_if_j_lt_offset.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y2);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    logic [1:0] OFFSET = 2'd1;\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    if (en[0]) begin\n"
                    "      for (int j = 0; j < OFFSET; j++) t[j] = a * b;\n"
                    "    end\n"
                    "    y2 = t[2];\n"
                    "  end\n"
                    "endmodule\n",
                    (),
                    ("top.y2", "top.t[2]"),
                ),
                (
                    "r2_2b_int_in_if_j_lt_offset.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y2);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    for (int i = 0; i < 1; i++) begin\n"
                    "      if (en[i]) begin\n"
                    "        int OFFSET = 1;\n"
                    "        for (int j = 0; j < OFFSET; j++) t[j] = a * b;\n"
                    "      end\n"
                    "    end\n"
                    "    y2 = t[2];\n"
                    "  end\n"
                    "endmodule\n",
                    (),
                    ("top.y2", "top.t[2]"),
                ),
            ]
            for fname, src, must_mul, must_zero in r2_cases:
                sv_r2 = _write_file(os.path.join(td, fname), src)
                proc, data = _run_lde_json([sv_r2], "top")
                self.assertEqual(proc.returncode, 0, (fname, proc.stderr))
                eps = _paths_by_ep(data)
                for ep in must_mul:
                    self.assertIn(ep, eps, (fname, eps))
                    self.assertGreaterEqual(eps[ep]["comb_fo4"], 20.0, (fname, ep, eps))
                for ep in must_zero:
                    self.assertEqual(eps.get(ep, {}).get("comb_fo4", 0.0), 0.0, (fname, ep, eps))

            # R3 BLOCKING-1 & BLOCKING-2: ForLoopStatement header ForVariableDeclaration shadowing.
            r3_cases = [
                (
                    "r3_b1_self_init_inc.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y3);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    for (int OFFSET = OFFSET; OFFSET < 4; OFFSET++) t[OFFSET] = a * b;\n"
                    "    y3 = t[3];\n"
                    "  end\n"
                    "endmodule\n",
                    (),
                    ("top.y3", "top.t[3]"),
                ),
                (
                    "r3_b1_self_bound_inc.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y0, y1, y2);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    for (int OFFSET = 0; OFFSET < OFFSET; OFFSET++) t[OFFSET] = a * b;\n"
                    "    y0 = t[0]; y1 = t[1]; y2 = t[2];\n"
                    "  end\n"
                    "endmodule\n",
                    (),
                    ("top.y0", "top.y1", "top.y2"),
                ),
                (
                    "r3_b1_self_step_inc.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y3);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    for (int OFFSET = 0; OFFSET < 4; OFFSET += OFFSET) t[OFFSET] = a * b;\n"
                    "    y3 = t[3];\n"
                    "  end\n"
                    "endmodule\n",
                    (),
                    ("top.y3",),
                ),
                (
                    "r3_b1_self_init_nonconstfor.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y3);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    for (int OFFSET = OFFSET; OFFSET < 4; OFFSET = OFFSET + 1) t[OFFSET] = a * b;\n"
                    "    y3 = t[3];\n"
                    "  end\n"
                    "endmodule\n",
                    (),
                    ("top.y3", "top.t[3]"),
                ),
                (
                    "r3_b2_multidecl_body_inc.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y3);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    for (int i = 0, OFFSET = 1; i < 1; i++) t[OFFSET] = a * b;\n"
                    "    y3 = t[3];\n"
                    "  end\n"
                    "endmodule\n",
                    (),
                    ("top.y3", "top.t[3]"),
                ),
                (
                    "r3_b2_multidecl_body_nonconstfor.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y3);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    for (int i = 0, OFFSET = 1; i < 1; i = i + 1) t[OFFSET] = a * b;\n"
                    "    y3 = t[3];\n"
                    "  end\n"
                    "endmodule\n",
                    (),
                    ("top.y3", "top.t[3]"),
                ),
                (
                    "r3_b2_multidecl_bound_inc.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y0, y1, y2);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    for (int i = 0, OFFSET = 1; i < OFFSET; i++) t[i] = a * b;\n"
                    "    y0 = t[0]; y1 = t[1]; y2 = t[2];\n"
                    "  end\n"
                    "endmodule\n",
                    (),
                    ("top.y0", "top.y1", "top.y2"),
                ),
                (
                    "r3_b2_multidecl_bound_nonconstfor.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y0, y1, y2);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    for (int i = 0, OFFSET = 1; i < OFFSET; i = i + 1) t[i] = a * b;\n"
                    "    y0 = t[0]; y1 = t[1]; y2 = t[2];\n"
                    "  end\n"
                    "endmodule\n",
                    (),
                    ("top.y0", "top.y1", "top.y2"),
                ),
                (
                    "r3_b2_bare_always_comb_for.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y3);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb for (int i = 0, OFFSET = 1; i < 1; i++) t[OFFSET] = a * b;\n"
                    "  assign t[3] = d[3];\n"
                    "  assign y3 = t[3];\n"
                    "endmodule\n",
                    (),
                    ("top.y3", "top.t[3]"),
                ),
                (
                    "r3_b2_multidecl_outer_int_restore.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y2_loop, y3_loop, y2_after);\n"
                    "  logic [31:0] t[4];\n"
                    "  logic [31:0] t2[4];\n"
                    "  always_comb begin\n"
                    "    int OFFSET = 2;\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    t2[0] = d[0]; t2[1] = d[1]; t2[2] = d[2]; t2[3] = d[3];\n"
                    "    for (int i = 0, OFFSET = 1; i < 1; i++) t[OFFSET] = a * b;\n"
                    "    t2[OFFSET] = a * b;\n"
                    "    y2_loop = t[2]; y3_loop = t[3]; y2_after = t2[2];\n"
                    "  end\n"
                    "endmodule\n",
                    ("top.y2_after",),
                    ("top.y2_loop", "top.y3_loop"),
                ),
                (
                    "r3_b2_loopvar_outer_int_restore.sv",
                    "module top(\n"
                    "  input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y2);\n"
                    "  logic [31:0] t[4];\n"
                    "  logic [31:0] t2[4];\n"
                    "  always_comb begin\n"
                    "    int i = 2;\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    t2[0] = d[0]; t2[1] = d[1]; t2[2] = d[2]; t2[3] = d[3];\n"
                    "    for (int i = 0; i < 1; i++) t[i] = a;\n"
                    "    t2[i] = a * b;\n"
                    "    y2 = t2[2];\n"
                    "  end\n"
                    "endmodule\n",
                    ("top.y2",),
                    (),
                ),
            ]
            for fname, src, must_mul, must_zero in r3_cases:
                sv_r3 = _write_file(os.path.join(td, fname), src)
                proc, data = _run_lde_json([sv_r3], "top")
                self.assertEqual(proc.returncode, 0, (fname, proc.stderr))
                eps = _paths_by_ep(data)
                for ep in must_mul:
                    self.assertIn(ep, eps, (fname, eps))
                    self.assertGreaterEqual(eps[ep]["comb_fo4"], 20.0, (fname, ep, eps))
                for ep in must_zero:
                    self.assertEqual(eps.get(ep, {}).get("comb_fo4", 0.0), 0.0, (fname, ep, eps))

            t_bare = pyslang.syntax.SyntaxTree.fromText(
                "module top #(parameter int OFFSET = 3) (input logic [31:0] a, b, output logic [31:0] y3);\n"
                "  logic [31:0] t[4];\n"
                "  always_comb for (int i = 0, OFFSET = 1; i < 1; i++) t[OFFSET] = a * b;\n"
                "  assign y3 = t[3];\n"
                "endmodule\n"
            )
            lm_bare = {}
            ast_extract.walk_json_for_assignments(json.loads(t_bare.root.to_json()), lm_bare, const_map={"OFFSET": 3})
            self.assertNotIn("t[3]", lm_bare, lm_bare)
            self.assertIn("t[OFFSET]", lm_bare, lm_bare)

            # Direct AST check: ForLoopStatement sequential & self-init shadowing.
            t_sh = pyslang.syntax.SyntaxTree.fromText(
                "module m;\n"
                "  logic [3:0] en; logic [31:0] t[4], a, b;\n"
                "  always_comb for (int OFFSET = en[OFFSET], j = en[OFFSET]; OFFSET < 1; OFFSET++) t[j] = a * b;\n"
                "  always_comb for (int k = en[OFFSET]; k < 1; k++) t[k] = a;\n"
                "endmodule\n"
            )
            mj = json.loads(t_sh.root.to_json())
            f_sh = ast_extract._fold_const_selects(mj["members"][2]["statement"], {"OFFSET": 3})
            inits_sh = f_sh["initializers"]
            self.assertEqual(
                inits_sh[0]["declarator"]["initializer"]["expr"]["selectors"][0]["selector"]["expr"]["kind"],
                "IdentifierName",
            )
            self.assertEqual(
                inits_sh[2]["declarator"]["initializer"]["expr"]["selectors"][0]["selector"]["expr"]["kind"],
                "IdentifierName",
            )
            f_pos = ast_extract._fold_const_selects(mj["members"][3]["statement"], {"OFFSET": 3})
            self.assertEqual(
                f_pos["initializers"][0]["declarator"]["initializer"]["expr"]["selectors"][0]["selector"]["expr"]["literal"]["text"],
                "3",
            )

    def test_02_keep20_sized_literal_index_arithmetic(self):
        with tempfile.TemporaryDirectory(prefix="lde_r3_k20_") as td:
            sv_1b = _write_file(
                os.path.join(td, "k20_1b.sv"),
                "module top(input logic [31:0] a, input logic [31:0] b[8], output logic [31:0] y);\n"
                "  logic [31:0] w[9];\n"
                "  always_comb begin\n"
                "    w[0] = a;\n"
                "    for (int i = 0; i < 8; i = i + 1) w[i + 1'b1] = w[i] + b[i];\n"
                "  end\n"
                "  assign y = w[8];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_1b], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertFalse(any("1'b1" in k for k in eps), list(eps))
            self.assertIn("top.y", eps)
            self.assertGreaterEqual(eps["top.y"]["comb_fo4"], 75.0)

            sv_4d = _write_file(
                os.path.join(td, "k20_4d.sv"),
                "module top(input logic [31:0] a, input logic [31:0] b[8], output logic [31:0] y);\n"
                "  logic [31:0] w[9];\n"
                "  always_comb begin\n"
                "    w[0] = a;\n"
                "    for (int i = 0; i < 8; i = i + 1) w[i + 4'd1] = w[i] + b[i];\n"
                "  end\n"
                "  assign y = w[8];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_4d], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertFalse(any("4'd" in k for k in eps), list(eps))
            self.assertIn("top.y", eps)
            self.assertGreaterEqual(eps["top.y"]["comb_fo4"], 75.0)

            # 2-bit literal addition wraps mod 4: (2'd3 + 2'd1) == 0.
            sv_wrap = _write_file(
                os.path.join(td, "k20_wrap.sv"),
                "module top(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [31:0] w[4];\n"
                "  always_comb begin\n"
                "    for (int i = 0; i < 1; i++) begin\n"
                "      w[0] = a;\n"
                "      w[2'd3 + 2'd1] = a * b;\n"
                "    end\n"
                "    y = w[0];\n"
                "  end\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_wrap], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertFalse(any("2'd" in k for k in eps), list(eps))
            self.assertIn("top.y", eps)
            self.assertGreaterEqual(eps["top.y"]["comb_fo4"], 20.0)
            self.assertTrue(any("Mul" in op for op in _stage_ops(eps["top.y"])), _stage_ops(eps["top.y"]))

            # LoopGenerate with sized localparam in indexed part-select.
            sv_gen = _write_file(
                os.path.join(td, "k20_gen.sv"),
                "module top(input logic [7:0] a, b, output logic [7:0] q);\n"
                "  for (genvar i = 0; i < 4; i++) begin : gl\n"
                "    localparam logic [3:0] K = i * 4'd2;\n"
                "    assign q[K +: 2] = a[K +: 2] + b[K +: 2];\n"
                "  end\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_gen], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertFalse(any("4'd" in k for k in eps), list(eps))
            for expected in ("top.q[0+:2]", "top.q[2+:2]", "top.q[4+:2]", "top.q[6+:2]"):
                self.assertIn(expected, eps, list(eps))

    def test_03_keep21_unsized_based_literals_wide(self):
        with tempfile.TemporaryDirectory(prefix="lde_r3_k21_") as td:
            sv = _write_file(
                os.path.join(td, "k21.sv"),
                "module top #(parameter longint LIMIT = 64'h8000_0000)\n"
                "            (input logic [31:0] a, b,\n"
                "             output logic [31:0] y, y3, y_false1, y_false2);\n"
                "  always_comb begin\n"
                "    y = a;\n"
                "    for (int i = 0; i < 1; i++)\n"
                "      if (LIMIT < 'h1_0000_0000) y = a * b;\n"
                "  end\n"
                "  always_comb begin\n"
                "    y3 = a;\n"
                "    for (int i = 0; i < 1; i++)\n"
                "      if ('d4294967296 > 0) y3 = a * b;\n"
                "  end\n"
                "  always_comb begin\n"
                "    y_false1 = a;\n"
                "    for (int i = 0; i < 1; i++)\n"
                "      if (LIMIT > 'h1_0000_0000) y_false1 = a * b;\n"
                "  end\n"
                "  always_comb begin\n"
                "    y_false2 = a;\n"
                "    for (int i = 0; i < 1; i++)\n"
                "      if ('sh1_0000_0000 > 0) y_false2 = a * b;\n"
                "  end\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            for ep in ("top.y", "top.y3"):
                self.assertIn(ep, eps, list(eps))
                self.assertGreaterEqual(eps[ep]["comb_fo4"], 20.0, ep)
                self.assertTrue(any("Mul" in op for op in _stage_ops(eps[ep])), (ep, _stage_ops(eps[ep])))
            for ep in ("top.y_false1", "top.y_false2"):
                self.assertEqual(eps.get(ep, {}).get("comb_fo4", 0.0), 0.0, ep)

        # Direct parity matrix vs pyslang 11.0.0.
        lit_cases = [
            "'h1_0000_0000",
            "'hffff_ffff",
            "'d4294967296",
            "'b1_0000_0000_0000_0000_0000_0000_0000_0000",
            "'o40000000000",
            "'sh7fff_ffff",
            "'sh8000_0000",
            "'shffff_ffff",
            "'sh1_0000_0000",
            "'sh2_0000_0000",
            "'sh3_0000_0000",
            "'sd2147483647",
            "'sd2147483648",
            "'sd4294967295",
            "'sd4294967296",
            "'sh0_8000_0000",
            "'sh00_ffff_ffff",
            "'h0000_0000_ffff_ffff",
            "'sd0000000000002147483648",
        ]
        sv_lits = (
            "module m;\n"
            + "".join(f"  localparam P{i} = {c};\n" for i, c in enumerate(lit_cases))
            + "endmodule\n"
        )
        tree = pyslang.syntax.SyntaxTree.fromText(sv_lits)
        comp = pyslang.ast.Compilation()
        comp.addSyntaxTree(tree)
        root = comp.getRoot().topInstances[0].body
        ast_j = json.loads(tree.root.to_json())
        for i, c in enumerate(lit_cases):
            sym = root.lookupName(f"P{i}")
            w, is_s = sym.type.bitWidth, sym.type.isSigned
            expected = int(sym.value.value)
            if is_s and expected >= (1 << (w - 1)):
                expected -= 1 << w
            expr = ast_j["members"][i]["parameter"]["declarators"][0]["initializer"]["expr"]
            self.assertEqual(const_eval.eval_const_sv_cond(expr), expected, c)

        # >1024-bit unsized based literal and malformed IntegerLiteralExpression fail closed to None.
        huge_node = {
            "kind": "IntegerVectorExpression",
            "base": {"text": "'h"},
            "value": {"text": "1" + ("0" * 256)},
            "size": {"text": ""},
        }
        self.assertIsNone(const_eval.eval_const_sv_cond(huge_node))
        self.assertIsNone(ast_extract._eval_select_index(huge_node))
        for bad_txt in ("'d+1", "'d-1", "'sd-1", "'ss1", "'h" + "1" + ("0" * 256)):
            bad_lit = {"kind": "IntegerLiteralExpression", "literal": {"text": bad_txt}}
            self.assertIsNone(const_eval.eval_const_sv_cond(bad_lit), bad_txt)
            self.assertIsNone(ast_extract._eval_select_index(bad_lit), bad_txt)

    def test_04_note26_wide_signed_sra_and_1b_keep3(self):
        with tempfile.TemporaryDirectory(prefix="lde_r3_n26_") as td:
            sv = _write_file(
                os.path.join(td, "n26.sv"),
                "module top(\n"
                "  input logic signed [31:0] a,\n"
                "  input logic [5:0] s,\n"
                "  input logic [31:0] p, q,\n"
                "  input logic signed as1,\n"
                "  input logic [31:0] u,\n"
                "  output logic [31:0] y1, y2, y_cat1, y_case1, y_add0\n"
                ");\n"
                "  logic [5:0] sm;\n"
                "  assign sm = p * q;\n"
                "  assign y1 = {a >>> s};\n"
                "  assign y2 = a >>> s;\n"
                "  assign y_cat1 = {(as1 >>> sm)} ? u : ~u;\n"
                "  always_comb case (as1 >>> sm) 32'd0: y_case1 = u; default: y_case1 = ~u; endcase\n"
                "  assign y_add0 = (as1 >>> sm) + 32'd0;\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y1"]["comb_fo4"], 10.2, places=6)
            self.assertAlmostEqual(eps["top.y2"]["comb_fo4"], 10.2, places=6)
            self.assertEqual(eps["top.y1"]["comb_fo4"], eps["top.y2"]["comb_fo4"])
            for ep in ("top.y_cat1", "top.y_case1", "top.y_add0"):
                self.assertIn(ep, eps, ep)
                self.assertGreaterEqual(eps[ep]["comb_fo4"], 20.0, ep)
                ops = _stage_ops(eps[ep])
                self.assertTrue(any("Mul" in op for op in ops), (ep, ops))
                self.assertTrue(any("Sra (gate)" in op for op in ops), (ep, ops))


if __name__ == "__main__":
    unittest.main()
