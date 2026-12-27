#!/usr/bin/env python3
"""PR #2 Round 4 review regression suite (KEEP-22/23, NOTE-32/35, Verifier R1/R2/R3/R4/R5, Hardening A/B)."""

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
import pyslang


def _run_lde_json(sv_files, top, extra_args=()):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r4_") as td:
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


class PR2ReviewRound4Test(unittest.TestCase):
    def _eval_case(self, td, fname, src):
        sv = _write_file(os.path.join(td, fname), src)
        proc, data = _run_lde_json([sv], "top")
        self.assertEqual(proc.returncode, 0, (fname, proc.stderr))
        return _paths_by_ep(data)

    def _assert_matches_ctrl(self, eps, ctrl_eps, fname, ep="top.y"):
        self.assertIn(ep, ctrl_eps, (fname, "ctrl missing", ep, list(ctrl_eps)))
        self.assertIn(ep, eps, (fname, "case missing", ep, list(eps)))
        self.assertEqual(
            eps[ep]["comb_fo4"],
            ctrl_eps[ep]["comb_fo4"],
            (fname, ep, eps[ep], ctrl_eps[ep]),
        )
        self.assertEqual(
            _stage_ops(eps[ep]),
            _stage_ops(ctrl_eps[ep]),
            (fname, ep, _stage_ops(eps[ep]), _stage_ops(ctrl_eps[ep])),
        )

    def test_01_keep22_param_select_under_runtime_if_matches_outside_read(self):
        with tempfile.TemporaryDirectory(prefix="lde_r4_k22_") as td:
            ctrl_23_3 = self._eval_case(
                td,
                "k22_ctrl_lit1.sv",
                "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [3:0][31:0] t;\n"
                "  always_comb begin\n"
                "    t = '0;\n"
                "    for (int i = 0; i < 4; i++) t[i] = d;\n"
                "    if (en[0]) t[1] = a * b;\n"
                "  end\n"
                "  assign y = t[1] ^ a;\n"
                "endmodule\n",
            )
            self.assertAlmostEqual(ctrl_23_3["top.y"]["comb_fo4"], 23.3, places=6)
            self.assertTrue(any("Mul" in op for op in _stage_ops(ctrl_23_3["top.y"])))
            self.assertTrue(any("Mux 2:1" in op for op in _stage_ops(ctrl_23_3["top.y"])))
            self.assertTrue(any("Xor" in op for op in _stage_ops(ctrl_23_3["top.y"])))

            ctrl_26_7 = self._eval_case(
                td,
                "k22_inside_for_ctrl_lit1.sv",
                "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [3:0][31:0] t;\n"
                "  always_comb begin\n"
                "    t = '0;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      t[i] = d;\n"
                "      if (en[i]) t[1] = a * b;\n"
                "    end\n"
                "  end\n"
                "  assign y = t[1] ^ a;\n"
                "endmodule\n",
            )
            self.assertAlmostEqual(ctrl_26_7["top.y"]["comb_fo4"], 26.7, places=6)
            self.assertTrue(any("Mux 5:1" in op for op in _stage_ops(ctrl_26_7["top.y"])))

            ctrl_21_6 = self._eval_case(
                td,
                "k22_ctrl_no_for.sv",
                "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  localparam int K = 1;\n"
                "  logic [3:0][31:0] t;\n"
                "  always_comb begin\n"
                "    t = '0;\n"
                "    if (en[0]) t[K] = a * b;\n"
                "  end\n"
                "  assign y = t[K] ^ a;\n"
                "endmodule\n",
            )
            self.assertAlmostEqual(ctrl_21_6["top.y"]["comb_fo4"], 21.6, places=6)

            for fname, src, ctrl_eps, exp_fo4 in (
                (
                    "k22_repro.sv",
                    "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  localparam int K = 1;\n"
                    "  logic [3:0][31:0] t;\n"
                    "  always_comb begin\n"
                    "    t = '0;\n"
                    "    for (int i = 0; i < 4; i++) t[i] = d;\n"
                    "    if (en[0]) t[K] = a * b;\n"
                    "  end\n"
                    "  assign y = t[K] ^ a;\n"
                    "endmodule\n",
                    ctrl_23_3,
                    None,
                ),
                (
                    "keep22_repro_read_t1.sv",
                    "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  localparam int K = 1;\n"
                    "  logic [3:0][31:0] t;\n"
                    "  always_comb begin\n"
                    "    t = '0;\n"
                    "    for (int i = 0; i < 4; i++) t[i] = d;\n"
                    "    if (en[0]) t[K] = a * b;\n"
                    "  end\n"
                    "  assign y = t[1] ^ a;\n"
                    "endmodule\n",
                    ctrl_23_3,
                    None,
                ),
                (
                    "same_block_read_tK.sv",
                    "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  localparam int K = 1;\n"
                    "  logic [3:0][31:0] t;\n"
                    "  always_comb begin\n"
                    "    t = '0;\n"
                    "    for (int i = 0; i < 4; i++) t[i] = d;\n"
                    "    if (en[0]) t[K] = a * b;\n"
                    "    y = t[K] ^ a;\n"
                    "  end\n"
                    "endmodule\n",
                    ctrl_23_3,
                    None,
                ),
                (
                    "same_block_read_t_2d1.sv",
                    "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  logic [3:0][31:0] t;\n"
                    "  always_comb begin\n"
                    "    t = '0;\n"
                    "    for (int i = 0; i < 4; i++) t[i] = d;\n"
                    "    if (en[0]) t[2'd1] = a * b;\n"
                    "    y = t[2'd1] ^ a;\n"
                    "  end\n"
                    "endmodule\n",
                    ctrl_23_3,
                    None,
                ),
                (
                    "same_block_read_t1_after_if_tK.sv",
                    "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  localparam int K = 1;\n"
                    "  logic [3:0][31:0] t;\n"
                    "  always_comb begin\n"
                    "    t = '0;\n"
                    "    for (int i = 0; i < 4; i++) t[i] = d;\n"
                    "    if (en[0]) t[K] = a * b;\n"
                    "    y = t[1] ^ a;\n"
                    "  end\n"
                    "endmodule\n",
                    ctrl_23_3,
                    None,
                ),
                (
                    "k22_inside_for.sv",
                    "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  localparam int K = 1;\n"
                    "  logic [3:0][31:0] t;\n"
                    "  always_comb begin\n"
                    "    t = '0;\n"
                    "    for (int i = 0; i < 4; i++) begin\n"
                    "      t[i] = d;\n"
                    "      if (en[i]) t[K] = a * b;\n"
                    "    end\n"
                    "  end\n"
                    "  assign y = t[K] ^ a;\n"
                    "endmodule\n",
                    ctrl_26_7,
                    None,
                ),
                (
                    "for_write_tK_same_block_read_tK.sv",
                    "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  localparam int K = 1;\n"
                    "  logic [3:0][31:0] t;\n"
                    "  always_comb begin\n"
                    "    t = '0;\n"
                    "    for (int i = 0; i < 4; i++) begin\n"
                    "      t[i] = d;\n"
                    "      if (en[i]) t[K] = a * b;\n"
                    "    end\n"
                    "    y = t[K] ^ a;\n"
                    "  end\n"
                    "endmodule\n",
                    ctrl_26_7,
                    None,
                ),
                (
                    "uncond_write_tK_then_if_read_tK.sv",
                    "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  localparam int K = 1;\n"
                    "  logic [3:0][31:0] t;\n"
                    "  always_comb begin\n"
                    "    t = '0;\n"
                    "    y = '0;\n"
                    "    for (int i = 0; i < 4; i++) t[i] = d;\n"
                    "    t[K] = a * b;\n"
                    "    if (en[0]) y = t[K] ^ a;\n"
                    "  end\n"
                    "endmodule\n",
                    None,
                    23.3,
                ),
                (
                    "else_write_tK_same_block_read_tK.sv",
                    "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  localparam int K = 1;\n"
                    "  logic [3:0][31:0] t;\n"
                    "  always_comb begin\n"
                    "    t = '0;\n"
                    "    for (int i = 0; i < 4; i++) t[i] = d;\n"
                    "    if (en[0]) t[0] = d;\n"
                    "    else t[K] = a * b;\n"
                    "    y = t[K] ^ a;\n"
                    "  end\n"
                    "endmodule\n",
                    None,
                    23.3,
                ),
                (
                    "const_if_1_tK_outside_read.sv",
                    "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  localparam int K = 1;\n"
                    "  logic [3:0][31:0] t;\n"
                    "  always_comb begin\n"
                    "    t = '0;\n"
                    "    for (int i = 0; i < 4; i++) t[i] = d;\n"
                    "    if (1) t[K] = a * b;\n"
                    "  end\n"
                    "  assign y = t[K] ^ a;\n"
                    "endmodule\n",
                    None,
                    21.6,
                ),
                (
                    "uncond_tK_outside_read.sv",
                    "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  localparam int K = 1;\n"
                    "  logic [3:0][31:0] t;\n"
                    "  always_comb begin\n"
                    "    t = '0;\n"
                    "    for (int i = 0; i < 4; i++) t[i] = d;\n"
                    "    t[K] = a * b;\n"
                    "  end\n"
                    "  assign y = t[K] ^ a;\n"
                    "endmodule\n",
                    None,
                    21.6,
                ),
            ):
                eps = self._eval_case(td, fname, src)
                if ctrl_eps is not None:
                    self._assert_matches_ctrl(eps, ctrl_eps, fname)
                else:
                    self.assertIn("top.y", eps, (fname, eps))
                    self.assertAlmostEqual(eps["top.y"]["comb_fo4"], exp_fo4, places=6, msg=(fname, eps["top.y"]))
                    ops = _stage_ops(eps["top.y"])
                    self.assertTrue(any("Mul" in op for op in ops), (fname, ops))
                    self.assertTrue(any("Xor" in op for op in ops), (fname, ops))

            # Header parameter K with no for-loop: both t[K] and t[1] reads match literal t[1] control.
            hdr_no_for_ctrl = self._eval_case(
                td,
                "k22_hdr_no_for_ctrl.sv",
                "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y, y1);\n"
                "  logic [3:0][31:0] t;\n"
                "  always_comb begin\n"
                "    t = '0;\n"
                "    if (en[0]) t[1] = a * b;\n"
                "  end\n"
                "  assign y = t[1] ^ a;\n"
                "  assign y1 = t[1] ^ a;\n"
                "endmodule\n",
            )
            hdr_no_for = self._eval_case(
                td,
                "k22_hdr_no_for_param.sv",
                "module top #(parameter int K = 1) (\n"
                "  input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y, y1);\n"
                "  logic [3:0][31:0] t;\n"
                "  always_comb begin\n"
                "    t = '0;\n"
                "    if (en[0]) t[K] = a * b;\n"
                "  end\n"
                "  assign y = t[K] ^ a;\n"
                "  assign y1 = t[1] ^ a;\n"
                "endmodule\n",
            )
            self._assert_matches_ctrl(hdr_no_for, hdr_no_for_ctrl, "k22_hdr_no_for_param.sv", ep="top.y")
            self._assert_matches_ctrl(hdr_no_for, hdr_no_for_ctrl, "k22_hdr_no_for_param.sv", ep="top.y1")

            case_ctrl = self._eval_case(
                td,
                "case_tK_ctrl.sv",
                "module top(input logic sel, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [3:0][31:0] t;\n"
                "  always_comb begin\n"
                "    t = '0;\n"
                "    case (sel)\n"
                "      1'b0: t[1] = d;\n"
                "      default: t[1] = a * b;\n"
                "    endcase\n"
                "  end\n"
                "  assign y = t[1] ^ a;\n"
                "endmodule\n",
            )
            case_eps = self._eval_case(
                td,
                "case_tK_read_write.sv",
                "module top(input logic sel, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  localparam int K = 1;\n"
                "  logic [3:0][31:0] t;\n"
                "  always_comb begin\n"
                "    t = '0;\n"
                "    case (sel)\n"
                "      1'b0: t[K] = d;\n"
                "      default: t[K] = a * b;\n"
                "    endcase\n"
                "  end\n"
                "  assign y = t[K] ^ a;\n"
                "endmodule\n",
            )
            self._assert_matches_ctrl(case_eps, case_ctrl, "case_tK_read_write.sv")

            # Caller local int K = 2 must not leak into inlined function f reading module localparam K = 1.
            # With hygienic callee-scope folding, f(t) resolves directly to module K = 1 ("t[1]").
            _fn_sh_src = (
                "module top(input logic [31:0] a, b, input logic [31:0] d[4], output logic [31:0] y);\n"
                "  localparam int K = 1;\n"
                "  logic [3:0][31:0] t;\n"
                "  function automatic logic [31:0] f(input logic [3:0][31:0] x);\n"
                "    f = x[K];\n"
                "  endfunction\n"
                "  always_comb begin\n"
                "    int K = 2;\n"
                "    t[0] = d[0]; t[1] = d[1]; t[2] = a * b; t[3] = d[3];\n"
                "    y = f(t);\n"
                "  end\n"
                "endmodule\n"
            )
            _fn_sh_rj = json.loads(pyslang.syntax.SyntaxTree.fromText(_fn_sh_src).root.to_json())
            _fn_sh_lm = {}
            ast_extract.walk_json_for_assignments(
                _fn_sh_rj, _fn_sh_lm,
                func_map=ast_extract.extract_function_decls(_fn_sh_rj),
                const_map={"K": 1},
            )
            self.assertEqual(ast_extract.extract_single_name(_fn_sh_lm.get("y")), "t[1]", _fn_sh_lm)
            fn_sh_e2e = self._eval_case(
                td,
                "fn_caller_local_shadow_e2e.sv",
                "module top #(parameter int K = 1) (\n"
                "  input logic [31:0] a, b, input logic [31:0] d[4], output logic [31:0] y);\n"
                "  logic [3:0][31:0] t;\n"
                "  function automatic logic [31:0] f(input logic [3:0][31:0] x);\n"
                "    f = x[K];\n"
                "  endfunction\n"
                "  always_comb begin\n"
                "    int K = 2;\n"
                "    t[0] = d[0]; t[1] = d[1]; t[2] = a * b; t[3] = d[3];\n"
                "    y = f(t);\n"
                "  end\n"
                "endmodule\n",
            )
            self.assertEqual(fn_sh_e2e.get("top.y", {}).get("comb_fo4", 0.0), 0.0, fn_sh_e2e)

            # Touched byte/nested-byte loop index controls (KEEP-19) with exact literal-control parity.
            k19_byte_ctrl = self._eval_case(
                td,
                "k19_touched_byte_ctrl.sv",
                "module top(\n"
                "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                "  output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  always_comb begin\n"
                "    t[3] = d[0];\n"
                "    if (en[0]) t[3] = a * b;\n"
                "    y = t[3];\n"
                "  end\n"
                "endmodule\n",
            )
            k19_nested_ctrl = self._eval_case(
                td,
                "k19_touched_nested_bytes_ctrl.sv",
                "module top(\n"
                "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[8],\n"
                "  output logic [31:0] y);\n"
                "  logic [31:0] t[8];\n"
                "  always_comb begin\n"
                "    for (int m = 0; m < 8; m++) t[m] = d[m];\n"
                "    if (en[1]) t[4] = a * b;\n"
                "    y = t[4];\n"
                "  end\n"
                "endmodule\n",
            )
            for fname, src, ctrl in (
                (
                    "k19_touched_byte.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    for (byte i = 0; i < 1; i++) begin\n"
                    "      t[i + OFFSET] = d[i];\n"
                    "      if (en[i]) t[i + OFFSET] = a * b;\n"
                    "    end\n"
                    "    y = t[3];\n"
                    "  end\n"
                    "endmodule\n",
                    k19_byte_ctrl,
                ),
                (
                    "k19_touched_nested_bytes.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[8],\n"
                    "  output logic [31:0] y);\n"
                    "  logic [31:0] t[8];\n"
                    "  always_comb begin\n"
                    "    for (int m = 0; m < 8; m++) t[m] = d[m];\n"
                    "    for (byte i = 0; i < 1; i++) begin\n"
                    "      for (byte j = 1; j < 2; j++) begin\n"
                    "        if (en[j]) t[i + j + OFFSET] = a * b;\n"
                    "      end\n"
                    "    end\n"
                    "    y = t[4];\n"
                    "  end\n"
                    "endmodule\n",
                    k19_nested_ctrl,
                ),
            ):
                eps = self._eval_case(td, fname, src)
                self._assert_matches_ctrl(eps, ctrl, fname)

            # Shadowing and modified mutable-scalar guards must stay fail-closed.
            for fname, src, zero_eps in (
                (
                    "k22_inner_shadow_guard.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y3);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    for (int i = 0; i < 1; i++) begin\n"
                    "      if (en[i]) begin\n"
                    "        int OFFSET = 1;\n"
                    "        t[i + OFFSET] = a * b;\n"
                    "      end\n"
                    "    end\n"
                    "    y3 = t[3];\n"
                    "  end\n"
                    "endmodule\n",
                    ("top.y3",),
                ),
                (
                    "k22_outer_mutable_guard.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y3);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    int OFFSET = 2;\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    for (int i = 0; i < 1; i++) begin\n"
                    "      if (en[i]) t[i + OFFSET] = a * b;\n"
                    "    end\n"
                    "    y3 = t[3];\n"
                    "  end\n"
                    "endmodule\n",
                    ("top.y3",),
                ),
                (
                    "k22_outer_mutable_modified_guard.sv",
                    "module top #(parameter int OFFSET = 3) (\n"
                    "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y2, y3);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    int OFFSET = 2;\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    for (int i = 0; i < 1; i++) begin\n"
                    "      if (en[i]) begin\n"
                    "        OFFSET = 1;\n"
                    "        t[i + OFFSET] = a * b;\n"
                    "      end\n"
                    "    end\n"
                    "    y2 = t[2]; y3 = t[3];\n"
                    "  end\n"
                    "endmodule\n",
                    ("top.y2", "top.y3"),
                ),
            ):
                eps = self._eval_case(td, fname, src)
                for zep in zero_eps:
                    self.assertEqual(eps.get(zep, {}).get("comb_fo4", 0.0), 0.0, (fname, zep, eps))

    def test_02_keep23_untouched_sized_literal_select_in_loop_and_func(self):
        with tempfile.TemporaryDirectory(prefix="lde_r4_k23_") as td:
            loop_ctrl = self._eval_case(
                td,
                "k23_loop_ctrl_t1.sv",
                "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  always_comb begin\n"
                "    t[1] = d;\n"
                "    for (int i = 0; i < 4; i = i + 1) if (en[i]) t[1] = a * b;\n"
                "  end\n"
                "  assign y = t[1] + d;\n"
                "endmodule\n",
            )
            self.assertAlmostEqual(loop_ctrl["top.y"]["comb_fo4"], 35.1, places=6)
            self.assertTrue(any("Mux 5:1" in op for op in _stage_ops(loop_ctrl["top.y"])))

            for fname, src in (
                (
                    "k23_loop_assign_step.sv",
                    "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    t[2'd1] = d;\n"
                    "    for (int i = 0; i < 4; i = i + 1) if (en[i]) t[2'd1] = a * b;\n"
                    "  end\n"
                    "  assign y = t[2'd1] + d;\n"
                    "endmodule\n",
                ),
                (
                    "k23_loop_inc_step.sv",
                    "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    t[2'd1] = d;\n"
                    "    for (int i = 0; i < 4; i++) if (en[i]) t[2'd1] = a * b;\n"
                    "  end\n"
                    "  assign y = t[2'd1] + d;\n"
                    "endmodule\n",
                ),
                (
                    "k23_inc_step_read_t2d1_same_block.sv",
                    "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    t[2'd1] = d;\n"
                    "    for (int i = 0; i < 4; i++) if (en[i]) t[2'd1] = a * b;\n"
                    "    y = t[2'd1] + d;\n"
                    "  end\n"
                    "endmodule\n",
                ),
            ):
                eps = self._eval_case(td, fname, src)
                self._assert_matches_ctrl(eps, loop_ctrl, fname)

            k23_same_blk_ctrl = self._eval_case(
                td,
                "k23_loop_write_2d1_read_1_ctrl.sv",
                "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  always_comb begin\n"
                "    for (int i = 0; i < 4; i++) t[i] = d;\n"
                "    for (int i = 0; i < 1; i++) if (en[i]) t[1] = a * b;\n"
                "    y = t[1] + d;\n"
                "  end\n"
                "endmodule\n",
            )
            k23_same_blk = self._eval_case(
                td,
                "k23_loop_write_2d1_read_1_same_block.sv",
                "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  always_comb begin\n"
                "    for (int i = 0; i < 4; i++) t[i] = d;\n"
                "    for (int i = 0; i < 1; i++) if (en[i]) t[2'd1] = a * b;\n"
                "    y = t[1] + d;\n"
                "  end\n"
                "endmodule\n",
            )
            self._assert_matches_ctrl(k23_same_blk, k23_same_blk_ctrl, "k23_loop_write_2d1_read_1_same_block.sv")
            self.assertAlmostEqual(k23_same_blk["top.y"]["comb_fo4"], 31.7, places=6)

            fn_ctrl = self._eval_case(
                td,
                "k23_func_ctrl_t2.sv",
                "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [3:0][31:0] t;\n"
                "  function automatic logic [31:0] f(input logic [3:0][31:0] x); f = x[2]; endfunction\n"
                "  always_comb begin\n"
                "    t = '0;\n"
                "    t[2] = d;\n"
                "    if (en[0]) t[2] = a * b;\n"
                "  end\n"
                "  assign y = f(t);\n"
                "endmodule\n",
            )
            self.assertAlmostEqual(fn_ctrl["top.y"]["comb_fo4"], 21.7, places=6)

            for fname, src in (
                (
                    "k23_func_untouched.sv",
                    "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  logic [3:0][31:0] t;\n"
                    "  function automatic logic [31:0] f(input logic [3:0][31:0] x); f = x[2'd2]; endfunction\n"
                    "  always_comb begin\n"
                    "    t = '0;\n"
                    "    t[2'd2] = d;\n"
                    "    if (en[0]) t[2'd2] = a * b;\n"
                    "  end\n"
                    "  assign y = f(t);\n"
                    "endmodule\n",
                ),
                (
                    "k23_func_arg_subst_sized_lit.sv",
                    "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  logic [3:0][31:0] t;\n"
                    "  function automatic logic [31:0] f(input logic [3:0][31:0] x, input int idx);\n"
                    "    f = x[idx];\n"
                    "  endfunction\n"
                    "  always_comb begin\n"
                    "    t = '0;\n"
                    "    t[2'd2] = d;\n"
                    "    if (en[0]) t[2'd2] = a * b;\n"
                    "  end\n"
                    "  assign y = f(t, 2'd2);\n"
                    "endmodule\n",
                ),
                (
                    "k23_func_read_2d2_writer_t2.sv",
                    "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  logic [3:0][31:0] t;\n"
                    "  function automatic logic [31:0] f(input logic [3:0][31:0] x); f = x[2'd2]; endfunction\n"
                    "  always_comb begin\n"
                    "    t = '0;\n"
                    "    t[2] = d;\n"
                    "    if (en[0]) t[2] = a * b;\n"
                    "  end\n"
                    "  assign y = f(t);\n"
                    "endmodule\n",
                ),
                (
                    "k23_func_touched_ctrl.sv",
                    "module top(input logic [3:0] en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  logic [3:0][31:0] t;\n"
                    "  function automatic logic [31:0] f(input logic [3:0][31:0] x, input int idx);\n"
                    "    f = x[idx + 2'd1];\n"
                    "  endfunction\n"
                    "  always_comb begin\n"
                    "    t = '0;\n"
                    "    t[2] = d;\n"
                    "    if (en[0]) t[2] = a * b;\n"
                    "  end\n"
                    "  assign y = f(t, 1);\n"
                    "endmodule\n",
                ),
            ):
                eps = self._eval_case(td, fname, src)
                self._assert_matches_ctrl(eps, fn_ctrl, fname)

            rng_loop_ctrl = self._eval_case(
                td,
                "k23_range_loop_ctrl.sv",
                "module top(input logic [3:0] en, input logic [7:0] a, b, d, output logic [7:0] y);\n"
                "  logic [7:0] w;\n"
                "  always_comb begin\n"
                "    w[7:0] = d;\n"
                "    for (int i = 0; i < 2; i = i + 1) if (en[i]) w[7:0] = a * b;\n"
                "  end\n"
                "  assign y = w[7:0] + d;\n"
                "endmodule\n",
            )
            rng_loop = self._eval_case(
                td,
                "k23_range_loop.sv",
                "module top(input logic [3:0] en, input logic [7:0] a, b, d, output logic [7:0] y);\n"
                "  logic [7:0] w;\n"
                "  always_comb begin\n"
                "    w[5'd7:5'd0] = d;\n"
                "    for (int i = 0; i < 2; i = i + 1) if (en[i]) w[5'd7:5'd0] = a * b;\n"
                "  end\n"
                "  assign y = w[5'd7:5'd0] + d;\n"
                "endmodule\n",
            )
            self._assert_matches_ctrl(rng_loop, rng_loop_ctrl, "k23_range_loop.sv")

            rng_fn_ctrl = self._eval_case(
                td,
                "k23_range_func_ctrl.sv",
                "module top(input logic [3:0] en, input logic [7:0] a, b, d, output logic [7:0] y);\n"
                "  logic [7:0] w;\n"
                "  function automatic logic [7:0] f(input logic [7:0] x); f = x[7:0]; endfunction\n"
                "  always_comb begin\n"
                "    w[7:0] = d;\n"
                "    if (en[0]) w[7:0] = a * b;\n"
                "  end\n"
                "  assign y = f(w);\n"
                "endmodule\n",
            )
            rng_fn = self._eval_case(
                td,
                "k23_range_func.sv",
                "module top(input logic [3:0] en, input logic [7:0] a, b, d, output logic [7:0] y);\n"
                "  logic [7:0] w;\n"
                "  function automatic logic [7:0] f(input logic [7:0] x); f = x[5'd7:5'd0]; endfunction\n"
                "  always_comb begin\n"
                "    w[5'd7:5'd0] = d;\n"
                "    if (en[0]) w[5'd7:5'd0] = a * b;\n"
                "  end\n"
                "  assign y = f(w);\n"
                "endmodule\n",
            )
            self._assert_matches_ctrl(rng_fn, rng_fn_ctrl, "k23_range_func.sv")

    def test_03_note32_unmodified_scalar_loop_bound_under_runtime_if_and_guards(self):
        with tempfile.TemporaryDirectory(prefix="lde_r4_n32_") as td:
            n32_lim_ctrl = self._eval_case(
                td,
                "n32_lim_ctrl.sv",
                "module top(input logic [3:0] en, input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  always_comb begin\n"
                "    for (int i = 0; i < 4; i++) t[i] = a;\n"
                "    if (en[0]) begin\n"
                "      for (int j = 0; j < 4; j++) t[j] = t[j] + b;\n"
                "    end\n"
                "    y = t[3];\n"
                "  end\n"
                "endmodule\n",
            )
            eps = self._eval_case(
                td,
                "n32_lim.sv",
                "module top(input logic [3:0] en, input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  always_comb begin\n"
                "    int lim;\n"
                "    lim = 4;\n"
                "    for (int i = 0; i < 4; i++) t[i] = a;\n"
                "    if (en[0]) begin\n"
                "      for (int j = 0; j < lim; j++) t[j] = t[j] + b;\n"
                "    end\n"
                "    y = t[3];\n"
                "  end\n"
                "endmodule\n",
            )
            self._assert_matches_ctrl(eps, n32_lim_ctrl, "n32_lim.sv")

            n32_per_iter_ctrl = self._eval_case(
                td,
                "n32_per_iter_ctrl.sv",
                "module top(input logic [3:0] en, input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  always_comb begin\n"
                "    for (int i = 0; i < 4; i++) t[i] = a;\n"
                "    for (int i = 0; i < 2; i++) begin\n"
                "      if (en[i]) begin\n"
                "        for (int j = 0; j < 2; j++) t[j] = t[j] + b;\n"
                "      end\n"
                "    end\n"
                "    y = t[1];\n"
                "  end\n"
                "endmodule\n",
            )
            eps = self._eval_case(
                td,
                "n32_per_iter.sv",
                "module top(input logic [3:0] en, input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  always_comb begin\n"
                "    for (int i = 0; i < 4; i++) t[i] = a;\n"
                "    for (int i = 0; i < 2; i++) begin\n"
                "      int n;\n"
                "      n = 2;\n"
                "      if (en[i]) begin\n"
                "        for (int j = 0; j < n; j++) t[j] = t[j] + b;\n"
                "      end\n"
                "    end\n"
                "    y = t[1];\n"
                "  end\n"
                "endmodule\n",
            )
            self._assert_matches_ctrl(eps, n32_per_iter_ctrl, "n32_per_iter.sv")

            # Verifier R1 Note 2: unmodified local scalar index inside runtime if.
            eps = self._eval_case(
                td,
                "n32_scalar_idx_in_if.sv",
                "module top(input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                "  output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  always_comb begin\n"
                "    int lim = 2;\n"
                "    for (int i = 0; i < 4; i++) t[i] = d[i];\n"
                "    if (en[0]) t[lim] = a * b;\n"
                "    y = t[lim];\n"
                "  end\n"
                "endmodule\n",
            )
            self.assertAlmostEqual(eps.get("top.y", {}).get("comb_fo4", 0.0), 21.7, places=6, msg=eps)
            self.assertTrue(any("Mul" in op for op in _stage_ops(eps["top.y"])))
            self.assertTrue(any("Mux 2:1" in op for op in _stage_ops(eps["top.y"])))

            # Modified or inner-shadowed scalar bound inside runtime if must stay fail-closed.
            for fname, src in (
                (
                    "n32_mod_in_if.sv",
                    "module top(input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    int lim;\n"
                    "    lim = 4;\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    if (en[0]) begin\n"
                    "      lim = 1;\n"
                    "      for (int j = 0; j < lim; j++) t[j] = a * b;\n"
                    "    end\n"
                    "    y = t[3];\n"
                    "  end\n"
                    "endmodule\n",
                ),
                (
                    "n32_mod_in_else.sv",
                    "module top(input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    int lim;\n"
                    "    lim = 4;\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    if (en[0]) begin\n"
                    "      for (int j = 0; j < lim; j++) t[j] = a * b;\n"
                    "    end else begin\n"
                    "      lim = 1;\n"
                    "    end\n"
                    "    y = t[3];\n"
                    "  end\n"
                    "endmodule\n",
                ),
                (
                    "n32_inner_shadow.sv",
                    "module top(input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    int lim;\n"
                    "    lim = 4;\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                    "    if (en[0]) begin\n"
                    "      int lim = 1;\n"
                    "      for (int j = 0; j < lim; j++) t[j] = a * b;\n"
                    "    end\n"
                    "    y = t[3];\n"
                    "  end\n"
                    "endmodule\n",
                ),
            ):
                eps = self._eval_case(td, fname, src)
                self.assertEqual(eps.get("top.y", {}).get("comb_fo4", 0.0), 0.0, (fname, eps))

            n32_shadow_ctrl = self._eval_case(
                td,
                "n32_outer_int_shadows_param_ctrl.sv",
                "module top(\n"
                "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                "  output logic [31:0] y0, y1, y2);\n"
                "  logic [31:0] t[4];\n"
                "  always_comb begin\n"
                "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                "    if (en[0]) begin\n"
                "      for (int j = 0; j < 1; j++) t[j] = a * b;\n"
                "    end\n"
                "    y0 = t[0]; y1 = t[1]; y2 = t[2];\n"
                "  end\n"
                "endmodule\n",
            )
            eps = self._eval_case(
                td,
                "n32_outer_int_shadows_param.sv",
                "module top #(parameter int OFFSET = 3) (\n"
                "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                "  output logic [31:0] y0, y1, y2);\n"
                "  logic [31:0] t[4];\n"
                "  always_comb begin\n"
                "    int OFFSET = 1;\n"
                "    t[0] = d[0]; t[1] = d[1]; t[2] = d[2]; t[3] = d[3];\n"
                "    if (en[0]) begin\n"
                "      for (int j = 0; j < OFFSET; j++) t[j] = a * b;\n"
                "    end\n"
                "    y0 = t[0]; y1 = t[1]; y2 = t[2];\n"
                "  end\n"
                "endmodule\n",
            )
            self._assert_matches_ctrl(eps, n32_shadow_ctrl, "n32_outer_int_shadows_param.sv", ep="top.y0")
            self.assertEqual(eps.get("top.y1", {}).get("comb_fo4", 0.0), 0.0, eps)
            self.assertEqual(n32_shadow_ctrl.get("top.y1", {}).get("comb_fo4", 0.0), 0.0, n32_shadow_ctrl)
            self.assertEqual(eps.get("top.y2", {}).get("comb_fo4", 0.0), 0.0, eps)
            self.assertEqual(n32_shadow_ctrl.get("top.y2", {}).get("comb_fo4", 0.0), 0.0, n32_shadow_ctrl)

    def test_04_fold_const_selects_synthetic_declarators_list(self):
        # Verifier R4 Note 1: synthetic ForVariableDeclaration using a "declarators" list.
        syn_for = {
            "kind": "ForLoopStatement",
            "initializers": [
                {
                    "kind": "ForVariableDeclaration",
                    "declarators": [
                        {
                            "kind": "Declarator",
                            "name": {"kind": "Identifier", "text": "OFFSET"},
                            "initializer": {
                                "kind": "EqualsValueClause",
                                "expr": {
                                    "kind": "IdentifierSelectName",
                                    "identifier": {"kind": "Identifier", "text": "en"},
                                    "selectors": [
                                        {
                                            "kind": "ElementSelect",
                                            "selector": {
                                                "kind": "BitSelect",
                                                "expr": {
                                                    "kind": "IdentifierName",
                                                    "identifier": {"kind": "Identifier", "text": "OFFSET"},
                                                },
                                            },
                                        }
                                    ],
                                },
                            },
                        },
                        {"kind": "Comma", "text": ","},
                        {
                            "kind": "Declarator",
                            "name": {"kind": "Identifier", "text": "j"},
                            "initializer": {
                                "kind": "EqualsValueClause",
                                "expr": {
                                    "kind": "IdentifierSelectName",
                                    "identifier": {"kind": "Identifier", "text": "en"},
                                    "selectors": [
                                        {
                                            "kind": "ElementSelect",
                                            "selector": {
                                                "kind": "BitSelect",
                                                "expr": {
                                                    "kind": "IdentifierName",
                                                    "identifier": {"kind": "Identifier", "text": "OFFSET"},
                                                },
                                            },
                                        }
                                    ],
                                },
                            },
                        },
                    ],
                }
            ],
            "statement": {
                "kind": "ExpressionStatement",
                "expr": {
                    "kind": "AssignmentExpression",
                    "left": {
                        "kind": "IdentifierSelectName",
                        "identifier": {"kind": "Identifier", "text": "t"},
                        "selectors": [
                            {
                                "kind": "ElementSelect",
                                "selector": {
                                    "kind": "BitSelect",
                                    "expr": {
                                        "kind": "IdentifierName",
                                        "identifier": {"kind": "Identifier", "text": "OFFSET"},
                                    },
                                },
                            }
                        ],
                    },
                    "right": {"kind": "IdentifierName", "identifier": {"kind": "Identifier", "text": "a"}},
                },
            },
        }
        folded = ast_extract._fold_const_selects(syn_for, {"OFFSET": 3})
        lhs_sel = folded["statement"]["expr"]["left"]["selectors"][0]["selector"]["expr"]
        self.assertEqual(lhs_sel["kind"], "IdentifierName", lhs_sel)
        self.assertEqual(lhs_sel["identifier"]["text"], "OFFSET", lhs_sel)
        decls = folded["initializers"][0]["declarators"]
        self.assertEqual(
            decls[0]["initializer"]["expr"]["selectors"][0]["selector"]["expr"]["kind"],
            "IdentifierName",
        )
        self.assertEqual(
            decls[2]["initializer"]["expr"]["selectors"][0]["selector"]["expr"]["kind"],
            "IdentifierName",
        )

    def test_05_hygienic_callee_scope_and_startpoint_order(self):
        with tempfile.TemporaryDirectory(prefix="lde_r4_hyg_") as td:
            # Verifier R2 BLOCKING-1 Repro A: caller local int lim=1 under runtime if
            # must NOT leak into callee f reading module param lim=3.
            ctrl_b1a = self._eval_case(
                td,
                "r2_b1a_ctrl.sv",
                "module top(\n"
                "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                "  output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  always_comb begin\n"
                "    t[0] = d[0]; t[1] = a * b; t[2] = d[2]; t[3] = d[3];\n"
                "    for (int i = 0; i < 1; i++) t[0] = d[0];\n"
                "    if (en[0]) y = t[3];\n"
                "    else y = d[0];\n"
                "  end\n"
                "endmodule\n",
            )
            eps_b1a = self._eval_case(
                td,
                "r2_b1a.sv",
                "module top #(parameter int lim = 3) (\n"
                "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                "  output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  function automatic logic [31:0] f(input logic [31:0] x[4]);\n"
                "    f = x[lim];\n"
                "  endfunction\n"
                "  always_comb begin\n"
                "    int lim = 1;\n"
                "    t[0] = d[0]; t[1] = a * b; t[2] = d[2]; t[3] = d[3];\n"
                "    for (int i = 0; i < 1; i++) t[0] = d[0];\n"
                "    if (en[0]) y = f(t);\n"
                "    else y = d[0];\n"
                "  end\n"
                "endmodule\n",
            )
            self._assert_matches_ctrl(eps_b1a, ctrl_b1a, "r2_b1a.sv")
            self.assertAlmostEqual(eps_b1a["top.y"]["comb_fo4"], 1.7, places=6, msg=eps_b1a["top.y"])
            self.assertFalse(any("Mul" in op for op in _stage_ops(eps_b1a["top.y"])), eps_b1a["top.y"])

            # Verifier R2 BLOCKING-1 Repro A (for-loop wrapping runtime if).
            ctrl_b1a_for = self._eval_case(
                td,
                "r2_b1a_for_ctrl.sv",
                "module top(\n"
                "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                "  output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  always_comb begin\n"
                "    t[0] = d[0]; t[1] = a * b; t[2] = d[2]; t[3] = d[3];\n"
                "    for (int i = 0; i < 1; i++) if (en[i]) y = t[3];\n"
                "  end\n"
                "endmodule\n",
            )
            eps_b1a_for = self._eval_case(
                td,
                "r2_b1a_for.sv",
                "module top #(parameter int lim = 3) (\n"
                "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                "  output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  function automatic logic [31:0] f(input logic [31:0] x[4]);\n"
                "    f = x[lim];\n"
                "  endfunction\n"
                "  always_comb begin\n"
                "    int lim = 1;\n"
                "    t[0] = d[0]; t[1] = a * b; t[2] = d[2]; t[3] = d[3];\n"
                "    for (int i = 0; i < 1; i++) if (en[i]) y = f(t);\n"
                "  end\n"
                "endmodule\n",
            )
            self.assertEqual(eps_b1a_for.get("top.y", {}).get("comb_fo4", 0.0), 0.0, eps_b1a_for)
            self.assertEqual(ctrl_b1a_for.get("top.y", {}).get("comb_fo4", 0.0), 0.0, ctrl_b1a_for)

            # Verifier R2 BLOCKING-1 Repro B: caller int K=2 vs callee module param K=1.
            ctrl_b1b = self._eval_case(
                td,
                "r2_b1b_ctrl.sv",
                "module top(\n"
                "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                "  output logic [31:0] y, output logic [31:0] y2);\n"
                "  logic [31:0] t[4];\n"
                "  always_comb begin\n"
                "    for (int i = 0; i < 4; i++) t[i] = d[i];\n"
                "    t[1] = a * b; t[2] = d[2];\n"
                "    if (en[0]) y = t[2] ^ t[1];\n"
                "    else y = d[0];\n"
                "    y2 = t[2];\n"
                "  end\n"
                "endmodule\n",
            )
            eps_b1b = self._eval_case(
                td,
                "r2_b1b.sv",
                "module top #(parameter int K = 1) (\n"
                "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                "  output logic [31:0] y, output logic [31:0] y2);\n"
                "  logic [31:0] t[4];\n"
                "  function automatic logic [31:0] f(input logic [31:0] x[4]);\n"
                "    f = x[K];\n"
                "  endfunction\n"
                "  always_comb begin\n"
                "    int K = 2;\n"
                "    for (int i = 0; i < 4; i++) t[i] = d[i];\n"
                "    t[1] = a * b; t[2] = d[2];\n"
                "    if (en[0]) y = t[K] ^ f(t);\n"
                "    else y = d[0];\n"
                "    y2 = t[K];\n"
                "  end\n"
                "endmodule\n",
            )
            self._assert_matches_ctrl(eps_b1b, ctrl_b1b, "r2_b1b.sv", ep="top.y")
            self.assertAlmostEqual(eps_b1b["top.y"]["comb_fo4"], 23.3, places=6, msg=eps_b1b["top.y"])
            self.assertEqual(eps_b1b.get("top.y2", {}).get("comb_fo4", 0.0), 0.0, eps_b1b)
            self.assertEqual(ctrl_b1b.get("top.y2", {}).get("comb_fo4", 0.0), 0.0, ctrl_b1b)

            # Verifier R2 BLOCKING-2: for-loop var idx colliding with module param idx=3.
            ctrl_b2 = self._eval_case(
                td,
                "r2_b2_ctrl.sv",
                "module top(\n"
                "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                "  output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  always_comb begin\n"
                "    t[0] = d[0]; t[1] = a * b; t[2] = d[2]; t[3] = d[3];\n"
                "    for (int i = 1; i < 2; i++) y = t[3];\n"
                "  end\n"
                "endmodule\n",
            )
            eps_b2 = self._eval_case(
                td,
                "r2_b2.sv",
                "module top #(parameter int idx = 3) (\n"
                "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                "  output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  function automatic logic [31:0] f(input logic [31:0] x[4]);\n"
                "    f = x[idx];\n"
                "  endfunction\n"
                "  always_comb begin\n"
                "    t[0] = d[0]; t[1] = a * b; t[2] = d[2]; t[3] = d[3];\n"
                "    for (int idx = 1; idx < 2; idx++) y = f(t);\n"
                "  end\n"
                "endmodule\n",
            )
            self.assertEqual(eps_b2.get("top.y", {}).get("comb_fo4", 0.0), 0.0, eps_b2)
            self.assertEqual(ctrl_b2.get("top.y", {}).get("comb_fo4", 0.0), 0.0, ctrl_b2)

            # Caller runtime local K shadows module param K=1 while callee f reads module K=1.
            _rt_src = (
                "module top #(parameter int K = 1) (\n"
                "  input logic [1:0] sel, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                "  output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  function automatic logic [31:0] f(input logic [31:0] v, input logic [31:0] x[4]);\n"
                "    f = v ^ x[K];\n"
                "  endfunction\n"
                "  always_comb begin\n"
                "    logic [1:0] K;\n"
                "    K = sel;\n"
                "    t[0] = d[0]; t[1] = a * b; t[2] = d[2]; t[3] = d[3];\n"
                "    y = t[K] ^ f(t[K], t);\n"
                "  end\n"
                "endmodule\n"
            )
            _rt_rj = json.loads(pyslang.syntax.SyntaxTree.fromText(_rt_src).root.to_json())
            _rt_lm = {}
            ast_extract.walk_json_for_assignments(
                _rt_rj, _rt_lm,
                func_map=ast_extract.extract_function_decls(_rt_rj),
                const_map={"K": 1},
            )
            _rt_sigs = sorted(ast_extract.extract_signals(_rt_lm.get("y", {})))
            self.assertIn("t[K]", _rt_sigs, _rt_lm)
            self.assertIn("t[1]", _rt_sigs, _rt_lm)

            # Formal parameter indexing: module param, caller local in runtime if,
            # sec. 13.4 narrow wrap/truncation, omitted default, mutated formal, nested call.
            ctrl_f1 = self._eval_case(
                td,
                "fn_formal_ctrl_t1.sv",
                "module top(input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                "  output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  always_comb begin\n"
                "    t[0] = d[0]; t[1] = a * b; t[2] = d[2]; t[3] = d[3];\n"
                "    y = t[1];\n"
                "  end\n"
                "endmodule\n",
            )
            ctrl_f2_if = self._eval_case(
                td,
                "fn_formal_ctrl_t2_if.sv",
                "module top(input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                "  output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  always_comb begin\n"
                "    t[0] = d[0]; t[1] = d[1]; t[2] = a * b; t[3] = d[3];\n"
                "    if (en[0]) y = t[2];\n"
                "    else y = d[0];\n"
                "  end\n"
                "endmodule\n",
            )
            for fname, src, ctrl in (
                (
                    "fn_formal_param_K.sv",
                    "module top #(parameter int K = 1) (\n"
                    "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y);\n"
                    "  logic [31:0] t[4];\n"
                    "  function automatic logic [31:0] f(input logic [31:0] x[4], input int idx);\n"
                    "    f = x[idx];\n"
                    "  endfunction\n"
                    "  always_comb begin\n"
                    "    t[0] = d[0]; t[1] = a * b; t[2] = d[2]; t[3] = d[3];\n"
                    "    y = f(t, K);\n"
                    "  end\n"
                    "endmodule\n",
                    ctrl_f1,
                ),
                (
                    "fn_formal_local_K_in_if.sv",
                    "module top #(parameter int K = 1) (\n"
                    "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y);\n"
                    "  logic [31:0] t[4];\n"
                    "  function automatic logic [31:0] f(input logic [31:0] x[4], input int idx);\n"
                    "    f = x[idx];\n"
                    "  endfunction\n"
                    "  always_comb begin\n"
                    "    int K = 2;\n"
                    "    t[0] = d[0]; t[1] = d[1]; t[2] = a * b; t[3] = d[3];\n"
                    "    for (int i = 0; i < 1; i++) t[0] = d[0];\n"
                    "    if (en[0]) y = f(t, K);\n"
                    "    else y = d[0];\n"
                    "  end\n"
                    "endmodule\n",
                    ctrl_f2_if,
                ),
                (
                    "fn_formal_narrow_trunc.sv",
                    "module top(input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y);\n"
                    "  logic [31:0] t[4];\n"
                    "  function automatic logic [31:0] f(input logic [31:0] x[4], input logic [1:0] idx);\n"
                    "    f = x[idx];\n"
                    "  endfunction\n"
                    "  always_comb begin\n"
                    "    t[0] = d[0]; t[1] = a * b; t[2] = d[2]; t[3] = d[3];\n"
                    "    y = f(t, 5);\n"
                    "  end\n"
                    "endmodule\n",
                    ctrl_f1,
                ),
                (
                    "fn_formal_default_param.sv",
                    "module top #(parameter int K = 1) (\n"
                    "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y);\n"
                    "  logic [31:0] t[4];\n"
                    "  function automatic logic [31:0] f(input logic [31:0] x[4], input int idx = K);\n"
                    "    f = x[idx];\n"
                    "  endfunction\n"
                    "  always_comb begin\n"
                    "    t[0] = d[0]; t[1] = a * b; t[2] = d[2]; t[3] = d[3];\n"
                    "    y = f(t);\n"
                    "  end\n"
                    "endmodule\n",
                    ctrl_f1,
                ),
                (
                    "fn_formal_mutated.sv",
                    "module top(input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y);\n"
                    "  logic [31:0] t[4];\n"
                    "  function automatic logic [31:0] f(input logic [31:0] x[4], input int idx);\n"
                    "    idx = idx + 1;\n"
                    "    return x[idx];\n"
                    "  endfunction\n"
                    "  always_comb begin\n"
                    "    t[0] = d[0]; t[1] = a * b; t[2] = d[2]; t[3] = d[3];\n"
                    "    y = f(t, 0);\n"
                    "  end\n"
                    "endmodule\n",
                    ctrl_f1,
                ),
            ):
                eps = self._eval_case(td, fname, src)
                self._assert_matches_ctrl(eps, ctrl, fname)

            # Nested caller-arg call: g sees caller's local K=2, not module K=1.
            eps_nested = self._eval_case(
                td,
                "fn_nested_caller_arg.sv",
                "module top #(parameter int K = 1) (\n"
                "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                "  output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  function automatic logic [31:0] g(input logic [31:0] x[4], input int idx);\n"
                "    return x[idx];\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f(input logic [31:0] v);\n"
                "    return v;\n"
                "  endfunction\n"
                "  always_comb begin\n"
                "    int K = 2;\n"
                "    t[0] = d[0]; t[1] = d[1]; t[2] = a * b; t[3] = d[3];\n"
                "    for (int i = 0; i < 1; i++) t[0] = d[0];\n"
                "    if (en[0]) y = f(g(t, K));\n"
                "    else y = d[0];\n"
                "  end\n"
                "endmodule\n",
            )
            self._assert_matches_ctrl(eps_nested, ctrl_f2_if, "fn_nested_caller_arg.sv")

            # Genvar collision: genvar g=1 must not leak into callee f reading module param g=3.
            ctrl_gv = self._eval_case(
                td,
                "fn_genvar_collision_ctrl.sv",
                "module top(input logic [31:0] a, b, input logic [31:0] d[4], output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  assign t[0] = d[0]; assign t[1] = a * b; assign t[2] = d[2]; assign t[3] = d[3];\n"
                "  assign y = t[3];\n"
                "endmodule\n",
            )
            eps_gv = self._eval_case(
                td,
                "fn_genvar_collision.sv",
                "module top #(parameter int g = 3) (\n"
                "  input logic [31:0] a, b, input logic [31:0] d[4], output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  function automatic logic [31:0] f(input logic [31:0] x[4]);\n"
                "    f = x[g];\n"
                "  endfunction\n"
                "  assign t[0] = d[0]; assign t[1] = a * b; assign t[2] = d[2]; assign t[3] = d[3];\n"
                "  for (genvar g = 1; g < 2; g++) begin : gen_g\n"
                "    assign y = f(t);\n"
                "  end\n"
                "endmodule\n",
            )
            self.assertEqual(eps_gv.get("top.y", {}).get("comb_fo4", 0.0), 0.0, eps_gv)
            self.assertEqual(ctrl_gv.get("top.y", {}).get("comb_fo4", 0.0), 0.0, ctrl_gv)

            # Package function collision: module top #(parameter int K=1) must NOT leak into pkg::f.
            _pkg_src = (
                "package p;\n"
                "  localparam int K = 3;\n"
                "  function automatic logic [31:0] f(input logic [31:0] x[4]);\n"
                "    f = x[K];\n"
                "  endfunction\n"
                "endpackage\n"
                "module top #(parameter int K = 1) (\n"
                "  input logic [31:0] a, b, input logic [31:0] d[4], output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  assign y = p::f(t);\n"
                "endmodule\n"
            )
            _pkg_rj = json.loads(pyslang.syntax.SyntaxTree.fromText(_pkg_src).root.to_json())
            _pkg_members = _pkg_rj["members"]
            _pkg_fmap = ast_extract.extract_function_decls(_pkg_members[0])
            _pkg_pm = ast_extract.extract_param_values(_pkg_members[0])
            _pkg_pt = ast_extract.extract_param_types(_pkg_members[0], _pkg_pm)
            for _rec in _pkg_fmap.values():
                _rec["scope_cm"] = _pkg_pm
                _rec["scope_pt"] = _pkg_pt
            _pkg_lm = {}
            ast_extract.walk_json_for_assignments(
                _pkg_members[1], _pkg_lm, func_map=_pkg_fmap, const_map={"K": 1},
            )
            self.assertEqual(ast_extract.extract_single_name(_pkg_lm.get("y")), "t[K]", _pkg_lm)

            # Function-local shadowing: int K=2 resolves to t[2]; localparam K=2 stays fail-closed t[K].
            for _label, _decl, _exp_sig in (
                ("fn_local_int_shadow", "int K = 2;", "t[2]"),
                ("fn_local_localparam_shadow", "localparam int K = 2;", "t[K]"),
            ):
                _fl_src = (
                    "module top #(parameter int K = 1) (\n"
                    "  input logic [31:0] d[4], output logic [31:0] y);\n"
                    "  logic [31:0] t[4];\n"
                    "  function automatic logic [31:0] f(input logic [31:0] x[4]);\n"
                    f"    {_decl}\n"
                    "    return x[K];\n"
                    "  endfunction\n"
                    "  assign y = f(t);\n"
                    "endmodule\n"
                )
                _fl_rj = json.loads(pyslang.syntax.SyntaxTree.fromText(_fl_src).root.to_json())
                _fl_lm = {}
                ast_extract.walk_json_for_assignments(
                    _fl_rj, _fl_lm,
                    func_map=ast_extract.extract_function_decls(_fl_rj),
                    const_map={"K": 1},
                )
                self.assertEqual(ast_extract.extract_single_name(_fl_lm.get("y")), _exp_sig, (_label, _fl_lm))

            # Verifier R2 NOTE-1: Startpoint memo display name must be order-independent.
            eps_ord1 = self._eval_case(
                td,
                "sp_order_1.sv",
                "module top #(parameter int IDX_W = 4) (\n"
                "  input logic [IDX_W-1:0] a, input logic [3:0] b,\n"
                "  output logic [3:0] y1, output logic [3:0] y2);\n"
                "  assign y1 = a[IDX_W-1:0] + b;\n"
                "  assign y2 = a[3:0] + b;\n"
                "endmodule\n",
            )
            eps_ord2 = self._eval_case(
                td,
                "sp_order_2.sv",
                "module top #(parameter int IDX_W = 4) (\n"
                "  input logic [IDX_W-1:0] a, input logic [3:0] b,\n"
                "  output logic [3:0] y2, output logic [3:0] y1);\n"
                "  assign y2 = a[3:0] + b;\n"
                "  assign y1 = a[IDX_W-1:0] + b;\n"
                "endmodule\n",
            )
            for _eps in (eps_ord1, eps_ord2):
                self.assertEqual(_eps["top.y1"]["stages"][0]["signal"], "top.a[IDX_W-1:0]", _eps["top.y1"])
                self.assertEqual(_eps["top.y2"]["stages"][0]["signal"], "top.a[3:0]", _eps["top.y2"])

            # Hardening A: f(t, g()) where g() returns module param K=1 while caller has int K=2.
            # Identifier returned by g() belongs to g()'s scope, so caller's K=2 must NOT leak.
            _ha_src = (
                "module top #(parameter int K = 1) (\n"
                "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                "  output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  function automatic int g();\n"
                "    return K;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f(input logic [31:0] x[4], input int idx);\n"
                "    return x[idx];\n"
                "  endfunction\n"
                "  always_comb begin\n"
                "    int K = 2;\n"
                "    t[0] = d[0]; t[1] = d[1]; t[2] = a * b; t[3] = d[3];\n"
                "    for (int i = 0; i < 1; i++) t[0] = d[0];\n"
                "    if (en[0]) y = f(t, g());\n"
                "    else y = d[0];\n"
                "  end\n"
                "endmodule\n"
            )
            _ha_rj = json.loads(pyslang.syntax.SyntaxTree.fromText(_ha_src).root.to_json())
            _ha_lm = {}
            ast_extract.walk_json_for_assignments(
                _ha_rj, _ha_lm,
                func_map=ast_extract.extract_function_decls(_ha_rj),
                const_map={"K": 1},
            )
            _ha_sigs = sorted(ast_extract.extract_signals(_ha_lm.get("y", {})))
            self.assertNotIn("t[2]", _ha_sigs, _ha_lm)
            self.assertIn("t[K]", _ha_sigs, _ha_lm)

            # Hardening B: concat-LHS formal write must mark idx as written so _callee_cm skips it.
            _hb_src = (
                "module top #(parameter int K = 0) (\n"
                "  input logic [31:0] d[4], output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  function automatic logic [31:0] f(input logic [31:0] x[4], input int idx);\n"
                "    logic c;\n"
                "    {c, idx} = idx + 1;\n"
                "    return x[idx];\n"
                "  endfunction\n"
                "  assign y = f(t, K);\n"
                "endmodule\n"
            )
            _hb_rj = json.loads(pyslang.syntax.SyntaxTree.fromText(_hb_src).root.to_json())
            _hb_fmap = ast_extract.extract_function_decls(_hb_rj)
            self.assertIn("idx", ast_extract._collect_proc_written_bases(_hb_fmap["f"]["items"]))
            _hb_lm = {}
            ast_extract.walk_json_for_assignments(
                _hb_rj, _hb_lm,
                func_map=_hb_fmap,
                const_map={"K": 0},
            )
            _hb_sigs = sorted(ast_extract.extract_signals(_hb_lm.get("y", {})))
            self.assertNotIn("t[0]", _hb_sigs, _hb_lm)
            self.assertNotIn("t[1]", _hb_sigs, _hb_lm)
            self.assertIn("t[K+1]", _hb_sigs, _hb_lm)

    def test_06_verifier_r3_generate_and_concat_soundness(self):
        # Verifier R3 BLOCKING-1: GenerateBlock & unrollable-False LoopGenerate shadow stripping.
        for _label, _src, _cm, _exp_in, _exp_not in (
            (
                "gb_localparam_shadow_K",
                "module top #(parameter int K = 1) (\n"
                "  input logic [31:0] a, b, input logic [31:0] d[4], output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  if (1) begin : gb\n"
                "    localparam int K = 2;\n"
                "    assign y = t[K];\n"
                "  end\n"
                "endmodule\n",
                {"K": 1},
                ("t[2]",),
                ("t[1]", "t[K]"),
            ),
            (
                "gb_localparam_shadow_K_plus_fn",
                "module top #(parameter int K = 1) (\n"
                "  input logic [31:0] a, b, input logic [31:0] d[4], output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  function automatic logic [31:0] f(input logic [31:0] x[4]);\n"
                "    f = x[K];\n"
                "  endfunction\n"
                "  if (1) begin : gb\n"
                "    localparam int K = 2;\n"
                "    assign y = t[K] ^ f(t);\n"
                "  end\n"
                "endmodule\n",
                {"K": 1},
                ("t[2]", "t[1]"),
                ("t[K]",),
            ),
            (
                "gb_unres_lp_K",
                "module top #(parameter int K = 1) (\n"
                "  input logic [31:0] d[4], output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  if (1) begin : gb\n"
                "    localparam int K = UNDEF_PARAM;\n"
                "    assign y = t[K];\n"
                "  end\n"
                "endmodule\n",
                {"K": 1},
                ("t[K]",),
                ("t[1]",),
            ),
            (
                "gb_signal_shadow_K",
                "module top #(parameter int K = 1) (\n"
                "  input logic [1:0] sel, input logic [31:0] d[4], output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  if (1) begin : gb\n"
                "    logic [1:0] K;\n"
                "    assign K = sel;\n"
                "    assign y = t[K];\n"
                "  end\n"
                "endmodule\n",
                {"K": 1},
                ("t[K]",),
                ("t[1]",),
            ),
            (
                "lg_unrollable_false_lp_shadow_K",
                "module top #(parameter int K = 1, parameter int N = 1) (\n"
                "  input logic [31:0] d[4], output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  for (genvar g = 0; g < N; g++) begin : gl\n"
                "    localparam int K = 2;\n"
                "    assign y = t[K];\n"
                "  end\n"
                "endmodule\n",
                {"K": 1},
                ("t[K]",),
                ("t[1]",),
            ),
            # Verifier R3 NOTE-2: unrollable LoopGenerate with unresolved / partial localparams.
            (
                "lg_unres_lp_K",
                "module top #(parameter int K = 1) (\n"
                "  input logic [31:0] d[4], output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  for (genvar g = 0; g < 1; g++) begin : gl\n"
                "    localparam int K = UNDEF_PARAM;\n"
                "    assign y = t[K];\n"
                "  end\n"
                "endmodule\n",
                {"K": 1},
                ("t[K]",),
                ("t[1]",),
            ),
            (
                "lg_partial_lp_K_M",
                "module top #(parameter int K = 1, parameter int M = 0) (\n"
                "  input logic [31:0] d[4], output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  for (genvar g = 0; g < 1; g++) begin : gl\n"
                "    localparam int K = 2;\n"
                "    localparam int M = UNDEF_PARAM;\n"
                "    assign y = t[K] ^ t[M];\n"
                "  end\n"
                "endmodule\n",
                {"K": 1, "M": 0},
                ("t[2]", "t[M]"),
                ("t[0]", "t[1]"),
            ),
        ):
            _rj = json.loads(pyslang.syntax.SyntaxTree.fromText(_src).root.to_json())
            _lm = {}
            ast_extract.walk_json_for_assignments(
                _rj, _lm,
                func_map=ast_extract.extract_function_decls(_rj),
                const_map=_cm,
            )
            _sigs = sorted(ast_extract.extract_signals(_lm.get("y", {})))
            for _s in _exp_in:
                self.assertIn(_s, _sigs, (_label, _sigs, _lm))
            for _s in _exp_not:
                self.assertNotIn(_s, _sigs, (_label, _sigs, _lm))

        # Verifier R3 BLOCKING-1 E2E: t[K] ^ t[1] inside GenerateBlock must NOT GF(2)-cancel to 0.0.
        with tempfile.TemporaryDirectory(prefix="lde_r4_r3_") as td:
            eps_gb_xor = self._eval_case(
                td,
                "gb_shadow_no_gf2_cancel.sv",
                "module top #(parameter int K = 1) (\n"
                "  input logic [31:0] a, b, input logic [31:0] d[4], output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  assign t[0] = d[0]; assign t[1] = a * b; assign t[2] = d[2]; assign t[3] = d[3];\n"
                "  if (1) begin : gb\n"
                "    localparam int K = 2;\n"
                "    assign y = t[K] ^ t[1];\n"
                "  end\n"
                "endmodule\n",
            )
            self.assertIn("top.y", eps_gb_xor, eps_gb_xor)
            self.assertAlmostEqual(eps_gb_xor["top.y"]["comb_fo4"], 21.6, places=6, msg=eps_gb_xor["top.y"])
            self.assertTrue(any("Mul" in op for op in _stage_ops(eps_gb_xor["top.y"])))
            self.assertTrue(any("Xor" in op for op in _stage_ops(eps_gb_xor["top.y"])))

            # Verifier R3 BLOCKING-2: concat-LHS writes must poison tracked scalars in _walk_const_for_item.
            for _label, _body in (
                (
                    "concat_write_in_if",
                    "    int K = 2; logic c;\n"
                    "    for (int i = 0; i < 4; i++) t[i] = d[i];\n"
                    "    t[2] = a * b;\n"
                    "    if (en[0]) begin {c, K} = {1'b0, 32'd3}; y = t[K]; end\n"
                    "    else y = d[0];\n",
                ),
                (
                    "concat_write_before_if",
                    "    int K = 2; logic c;\n"
                    "    for (int i = 0; i < 4; i++) t[i] = d[i];\n"
                    "    t[2] = a * b;\n"
                    "    {c, K} = {1'b0, 32'd3};\n"
                    "    if (en[0]) y = t[K];\n"
                    "    else y = d[0];\n",
                ),
            ):
                _c_src = (
                    "module top #(parameter int K = 1) (\n"
                    "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    f"{_body}"
                    "  end\n"
                    "endmodule\n"
                )
                _c_rj = json.loads(pyslang.syntax.SyntaxTree.fromText(_c_src).root.to_json())
                _c_lm = {}
                ast_extract.walk_json_for_assignments(_c_rj, _c_lm, const_map={"K": 1})
                _c_sigs = sorted(ast_extract.extract_signals(_c_lm.get("y", {})))
                self.assertIn("t[K]", _c_sigs, (_label, _c_sigs, _c_lm))
                self.assertNotIn("t[2]", _c_sigs, (_label, _c_sigs, _c_lm))

            for _fname, _body in (
                (
                    "r3_b2_concat_mod_lim_else.sv",
                    "    int lim = 4; logic c;\n"
                    "    for (int i = 0; i < 4; i++) t[i] = d[i];\n"
                    "    if (en[0]) begin for (int j = 0; j < lim; j++) t[j] = a * b; end\n"
                    "    else begin {c, lim} = {1'b0, 32'd1}; end\n"
                    "    y = t[3];\n",
                ),
                (
                    "r3_b2_nested_concat_mod_lim_then.sv",
                    "    int lim = 4; logic c, d_bit;\n"
                    "    for (int i = 0; i < 4; i++) t[i] = d[i];\n"
                    "    if (en[0]) begin {c, {d_bit, lim}} = {2'b0, 32'd1}; for (int j = 0; j < lim; j++) t[j] = a * b; end\n"
                    "    y = t[3];\n",
                ),
            ):
                _eps = self._eval_case(
                    td,
                    _fname,
                    "module top(input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    f"{_body}"
                    "  end\n"
                    "endmodule\n",
                )
                self.assertEqual(_eps.get("top.y", {}).get("comb_fo4", 0.0), 0.0, (_fname, _eps))

        # Verifier R3 BLOCKING-3: nested concat-LHS formal writes must be marked written.
        for _label, _lhs in (
            ("nested_double_brace", "{{c, idx}}"),
            ("nested_inner_brace", "{c, {d_bit, idx}}"),
        ):
            _nc_src = (
                "module top #(parameter int K = 0) (\n"
                "  input logic [31:0] d[4], output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  function automatic logic [31:0] f(input logic [31:0] x[4], input int idx);\n"
                "    logic c, d_bit;\n"
                f"    {_lhs} = idx + 1;\n"
                "    return x[idx];\n"
                "  endfunction\n"
                "  assign y = f(t, K);\n"
                "endmodule\n"
            )
            _nc_rj = json.loads(pyslang.syntax.SyntaxTree.fromText(_nc_src).root.to_json())
            _nc_fmap = ast_extract.extract_function_decls(_nc_rj)
            self.assertIn("idx", ast_extract._collect_proc_written_bases(_nc_fmap["f"]["items"]), _label)
            _nc_lm = {}
            ast_extract.walk_json_for_assignments(_nc_rj, _nc_lm, func_map=_nc_fmap, const_map={"K": 0})
            _nc_sigs = sorted(ast_extract.extract_signals(_nc_lm.get("y", {})))
            self.assertIn("t[K+1]", _nc_sigs, (_label, _nc_sigs, _nc_lm))
            self.assertNotIn("t[0]", _nc_sigs, (_label, _nc_sigs, _nc_lm))
            self.assertNotIn("t[1]", _nc_sigs, (_label, _nc_sigs, _nc_lm))

    def test_07_verifier_r4_streaming_and_call_mutation_soundness(self):
        with tempfile.TemporaryDirectory(prefix="lde_r4_r4_") as td:
            # Verifier R4 BLOCKING-1 Repro A: streaming concat LHS in always_comb.
            for _label, _body in (
                (
                    "stream_rshift_before_if",
                    "    {>>{c, K}} = {1'b0, 32'd3};\n"
                    "    if (en[0]) y = t[K]; else y = d[0];\n",
                ),
                (
                    "stream_rshift_in_if",
                    "    if (en[0]) begin {>>{c, K}} = {1'b0, 32'd3}; y = t[K]; end else y = d[0];\n",
                ),
                (
                    "stream_lshift_before_if",
                    "    {<<{c, K}} = {1'b0, 32'd3};\n"
                    "    if (en[0]) y = t[K]; else y = d[0];\n",
                ),
                (
                    "stream_slice_lshift_before_if",
                    "    {<< 8 {c, K}} = {1'b0, 32'd3};\n"
                    "    if (en[0]) y = t[K]; else y = d[0];\n",
                ),
            ):
                _src = (
                    "module top #(parameter int K = 1) (\n"
                    "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y);\n"
                    "  logic [31:0] t[4];\n"
                    "  always_comb begin\n"
                    "    int K = 2; logic c;\n"
                    "    for (int i = 0; i < 4; i++) t[i] = d[i];\n"
                    "    t[3] = a * b;\n"
                    f"{_body}"
                    "  end\n"
                    "endmodule\n"
                )
                _rj = json.loads(pyslang.syntax.SyntaxTree.fromText(_src).root.to_json())
                _lm = {}
                ast_extract.walk_json_for_assignments(_rj, _lm, const_map={"K": 1})
                _sigs = sorted(ast_extract.extract_signals(_lm.get("y", {})))
                self.assertIn("t[K]", _sigs, (_label, _sigs, _lm))
                self.assertNotIn("t[2]", _sigs, (_label, _sigs, _lm))
                _eps = self._eval_case(td, f"{_label}.sv", _src)
                self.assertAlmostEqual(_eps["top.y"]["comb_fo4"], 21.7, places=6, msg=(_label, _eps["top.y"]))
                self.assertTrue(any("Mul" in op for op in _stage_ops(_eps["top.y"])), (_label, _eps["top.y"]))

            # Verifier R4 BLOCKING-1 Repro B: streaming concat LHS inside inlined function.
            for _label, _lhs in (
                ("fn_stream_rshift", "{>>{c, idx}}"),
                ("fn_stream_lshift", "{<<{c, idx}}"),
                ("fn_stream_slice8", "{>> 8 {c, idx}}"),
            ):
                _src = (
                    "module top #(parameter int K = 0) (\n"
                    "  input logic [31:0] a, b, input logic [31:0] d[4], output logic [31:0] y);\n"
                    "  logic [31:0] t[4];\n"
                    "  assign t[0] = d[0]; assign t[1] = d[1]; assign t[2] = d[2]; assign t[3] = a * b;\n"
                    "  function automatic logic [31:0] f(input logic [31:0] x[4], input int idx);\n"
                    "    logic c;\n"
                    f"    {_lhs} = {{1'b0, 32'd3}};\n"
                    "    return x[idx];\n"
                    "  endfunction\n"
                    "  assign y = f(t, K);\n"
                    "endmodule\n"
                )
                _rj = json.loads(pyslang.syntax.SyntaxTree.fromText(_src).root.to_json())
                _fmap = ast_extract.extract_function_decls(_rj)
                self.assertIn("idx", ast_extract._collect_proc_written_bases(_fmap["f"]["items"], func_map=_fmap), _label)
                _lm = {}
                ast_extract.walk_json_for_assignments(_rj, _lm, func_map=_fmap, const_map={"K": 0})
                _sigs = sorted(ast_extract.extract_signals(_lm.get("y", {})))
                self.assertIn("t[K]", _sigs, (_label, _sigs, _lm))
                self.assertNotIn("t[0]", _sigs, (_label, _sigs, _lm))
                _eps = self._eval_case(td, f"{_label}.sv", _src)
                self.assertAlmostEqual(_eps["top.y"]["comb_fo4"], 20.0, places=6, msg=(_label, _eps["top.y"]))

            # Streaming concat LHS modifying loop bound lim in else branch.
            _eps_lim_st = self._eval_case(
                td,
                "r4_b1_stream_mod_lim_else.sv",
                "module top(input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                "  output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  always_comb begin\n"
                "    int lim = 4; logic c;\n"
                "    for (int i = 0; i < 4; i++) t[i] = d[i];\n"
                "    if (en[0]) begin for (int j = 0; j < lim; j++) t[j] = a * b; end\n"
                "    else begin {>>{c, lim}} = {1'b0, 32'd1}; end\n"
                "    y = t[3];\n"
                "  end\n"
                "endmodule\n",
            )
            self.assertEqual(_eps_lim_st.get("top.y", {}).get("comb_fo4", 0.0), 0.0, _eps_lim_st)

            # Verifier R4 BLOCKING-2: mutating call args (ANSI output/inout, non-ANSI output, task output).
            for _label, _decl, _has_mut in (
                ("ansi_output", "function automatic void bump(output int v); v = 3; endfunction", True),
                ("ansi_inout", "function automatic void bump(inout int v); v = 3; endfunction", True),
                ("non_ansi_output", "function automatic void bump; output int v; v = 3; endfunction", True),
                ("ansi_output_carryover", "function automatic void bump(output int a, v); a = 0; v = 3; endfunction", True),
                ("task_output", "task bump(output int v); v = 3; endtask", None),
            ):
                _call = "bump(0, idx);" if _label == "ansi_output_carryover" else "bump(idx);"
                _fn_src = (
                    "module top #(parameter int K = 0) (\n"
                    "  input logic [31:0] a, b, input logic [31:0] d[4], output logic [31:0] y);\n"
                    "  logic [31:0] t[4];\n"
                    "  assign t[0] = d[0]; assign t[1] = d[1]; assign t[2] = d[2]; assign t[3] = a * b;\n"
                    f"  {_decl}\n"
                    "  function automatic logic [31:0] f(input logic [31:0] x[4], input int idx);\n"
                    f"    {_call}\n"
                    "    return x[idx];\n"
                    "  endfunction\n"
                    "  assign y = f(t, K);\n"
                    "endmodule\n"
                )
                _rj = json.loads(pyslang.syntax.SyntaxTree.fromText(_fn_src).root.to_json())
                _fmap = ast_extract.extract_function_decls(_rj)
                if _has_mut is not None:
                    self.assertTrue(_fmap["bump"]["has_mut_port"], (_label, _fmap["bump"]))
                self.assertIn("idx", ast_extract._collect_proc_written_bases(_fmap["f"]["items"], func_map=_fmap), _label)
                _lm = {}
                ast_extract.walk_json_for_assignments(_rj, _lm, func_map=_fmap, const_map={"K": 0})
                _sigs = sorted(ast_extract.extract_signals(_lm.get("y", {})))
                self.assertIn("t[K]", _sigs, (_label, _sigs, _lm))
                self.assertNotIn("t[0]", _sigs, (_label, _sigs, _lm))
                if _label in ("ansi_output", "ansi_inout", "non_ansi_output"):
                    _eps = self._eval_case(td, f"r4_b2_fn_{_label}.sv", _fn_src)
                    self.assertAlmostEqual(_eps["top.y"]["comb_fo4"], 20.0, places=6, msg=(_label, _eps["top.y"]))

            # Mutating call args in always_comb: before if, inside if, void'(), DataDeclaration init.
            for _label, _helper, _body in (
                (
                    "bump_before_if",
                    "function automatic void bump(output int v); v = 3; endfunction",
                    "    bump(K);\n    if (en[0]) y = t[K]; else y = d[0];\n",
                ),
                (
                    "bump_in_if",
                    "function automatic void bump(output int v); v = 3; endfunction",
                    "    if (en[0]) begin bump(K); y = t[K]; end else y = d[0];\n",
                ),
                (
                    "bump_void_cast",
                    "function automatic int bump_ret(output int v); v = 3; return 0; endfunction",
                    "    void'(bump_ret(K));\n    if (en[0]) y = t[K]; else y = d[0];\n",
                ),
                (
                    "bump_data_decl_init",
                    "function automatic int bump_ret(output int v); v = 3; return 0; endfunction",
                    "    begin int z = bump_ret(K); if (en[0]) y = t[K]; else y = d[0]; end\n",
                ),
            ):
                _ac_src = (
                    "module top #(parameter int K = 1) (\n"
                    "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y);\n"
                    "  logic [31:0] t[4];\n"
                    f"  {_helper}\n"
                    "  always_comb begin\n"
                    "    int K = 2;\n"
                    "    for (int i = 0; i < 4; i++) t[i] = d[i];\n"
                    "    t[3] = a * b;\n"
                    f"{_body}"
                    "  end\n"
                    "endmodule\n"
                )
                _rj = json.loads(pyslang.syntax.SyntaxTree.fromText(_ac_src).root.to_json())
                _lm = {}
                ast_extract.walk_json_for_assignments(
                    _rj, _lm, func_map=ast_extract.extract_function_decls(_rj), const_map={"K": 1},
                )
                _sigs = sorted(ast_extract.extract_signals(_lm.get("y", {})))
                self.assertIn("t[K]", _sigs, (_label, _sigs, _lm))
                self.assertNotIn("t[2]", _sigs, (_label, _sigs, _lm))
                _eps = self._eval_case(td, f"r4_b2_ac_{_label}.sv", _ac_src)
                self.assertAlmostEqual(_eps["top.y"]["comb_fo4"], 21.7, places=6, msg=(_label, _eps["top.y"]))
                self.assertTrue(any("Mul" in op for op in _stage_ops(_eps["top.y"])), (_label, _eps["top.y"]))

            # else bump(lim); must poison lim so the loop does not falsely unroll to t[3].
            _eps_lim_bump = self._eval_case(
                td,
                "r4_b2_bump_mod_lim_else.sv",
                "module top(input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                "  output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  function automatic void bump(output int v); v = 1; endfunction\n"
                "  always_comb begin\n"
                "    int lim = 4;\n"
                "    for (int i = 0; i < 4; i++) t[i] = d[i];\n"
                "    if (en[0]) begin for (int j = 0; j < lim; j++) t[j] = a * b; end\n"
                "    else begin bump(lim); end\n"
                "    y = t[3];\n"
                "  end\n"
                "endmodule\n",
            )
            self.assertEqual(_eps_lim_bump.get("top.y", {}).get("comb_fo4", 0.0), 0.0, _eps_lim_bump)

            # Positive control: pure input-only helper does NOT poison caller local int K = 2.
            _pure_src = (
                "module top #(parameter int K = 1) (\n"
                "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                "  output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  function automatic logic [31:0] pure_helper(input int v);\n"
                "    return {31'd0, v[0]};\n"
                "  endfunction\n"
                "  always_comb begin\n"
                "    int K = 2;\n"
                "    for (int i = 0; i < 4; i++) t[i] = d[i];\n"
                "    t[2] = a * b;\n"
                "    if (en[0]) y = pure_helper(K) ^ t[K];\n"
                "    else y = d[0];\n"
                "  end\n"
                "endmodule\n"
            )
            _pure_rj = json.loads(pyslang.syntax.SyntaxTree.fromText(_pure_src).root.to_json())
            _pure_fmap = ast_extract.extract_function_decls(_pure_rj)
            self.assertFalse(_pure_fmap["pure_helper"]["has_mut_port"], _pure_fmap["pure_helper"])
            _pure_lm = {}
            ast_extract.walk_json_for_assignments(_pure_rj, _pure_lm, func_map=_pure_fmap, const_map={"K": 1})
            _pure_sigs = sorted(ast_extract.extract_signals(_pure_lm.get("y", {})))
            self.assertIn("t[2]", _pure_sigs, (_pure_sigs, _pure_lm))
            self.assertNotIn("t[K]", _pure_sigs, (_pure_sigs, _pure_lm))

            # Verifier R5 BLOCKING-1: multi-declarator DataDeclaration poisoning order.
            for _label, _decl_stmt in (
                ("r5_multi_bump_ret", "    int K = 2, z = bump_ret(K);\n"),
                ("r5_multi_inc", "    int K = 2, z = K++;\n"),
                ("r5_multi_assign_expr", "    int K = 2, z = (K = 3);\n"),
                ("r5_multi_arr_init", "    int K = 2, arr[2] = '{bump_ret(K), 0};\n"),
            ):
                _r5_src = (
                    "module top #(parameter int K = 1) (\n"
                    "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                    "  output logic [31:0] y);\n"
                    "  logic [31:0] t[4];\n"
                    "  function automatic int bump_ret(output int v); v = 3; return 0; endfunction\n"
                    "  always_comb begin\n"
                    f"{_decl_stmt}"
                    "    for (int i = 0; i < 4; i++) t[i] = d[i];\n"
                    "    t[3] = a * b;\n"
                    "    if (en[0]) y = t[K]; else y = d[0];\n"
                    "  end\n"
                    "endmodule\n"
                )
                _rj = json.loads(pyslang.syntax.SyntaxTree.fromText(_r5_src).root.to_json())
                _lm = {}
                ast_extract.walk_json_for_assignments(
                    _rj, _lm, func_map=ast_extract.extract_function_decls(_rj), const_map={"K": 1},
                )
                _sigs = sorted(ast_extract.extract_signals(_lm.get("y", {})))
                self.assertIn("t[K]", _sigs, (_label, _sigs, _lm))
                self.assertNotIn("t[2]", _sigs, (_label, _sigs, _lm))
                _eps = self._eval_case(td, f"{_label}.sv", _r5_src)
                self.assertAlmostEqual(_eps["top.y"]["comb_fo4"], 21.7, places=6, msg=(_label, _eps["top.y"]))
                self.assertTrue(any("Mul" in op for op in _stage_ops(_eps["top.y"])), (_label, _eps["top.y"]))

            # Inner-block multi-declarator mutating outer K before shadowing K.
            _r5_inner_src = (
                "module top #(parameter int K = 1) (\n"
                "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                "  output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  function automatic int bump_ret(output int v); v = 3; return 0; endfunction\n"
                "  always_comb begin\n"
                "    int K = 2;\n"
                "    for (int i = 0; i < 4; i++) t[i] = d[i];\n"
                "    t[3] = a * b;\n"
                "    begin int M = bump_ret(K), K = 1; end\n"
                "    if (en[0]) y = t[K]; else y = d[0];\n"
                "  end\n"
                "endmodule\n"
            )
            _rj_in = json.loads(pyslang.syntax.SyntaxTree.fromText(_r5_inner_src).root.to_json())
            _lm_in = {}
            ast_extract.walk_json_for_assignments(
                _rj_in, _lm_in, func_map=ast_extract.extract_function_decls(_rj_in), const_map={"K": 1},
            )
            _sigs_in = sorted(ast_extract.extract_signals(_lm_in.get("y", {})))
            self.assertIn("t[K]", _sigs_in, (_sigs_in, _lm_in))
            self.assertNotIn("t[2]", _sigs_in, (_sigs_in, _lm_in))
            _eps_in = self._eval_case(td, "r5_inner_multi_shadow.sv", _r5_inner_src)
            self.assertAlmostEqual(_eps_in["top.y"]["comb_fo4"], 21.7, places=6, msg=_eps_in["top.y"])
            self.assertTrue(any("Mul" in op for op in _stage_ops(_eps_in["top.y"])), _eps_in["top.y"])

            # Multi-declarator loop-bound mutation must stay fail-closed (not unrolled).
            _eps_r5_lim = self._eval_case(
                td,
                "r5_multi_lim_bump.sv",
                "module top(input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                "  output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  function automatic int bump_ret(output int v); v = 1; return 0; endfunction\n"
                "  always_comb begin\n"
                "    int lim = 4, z = bump_ret(lim);\n"
                "    for (int i = 0; i < 4; i++) t[i] = d[i];\n"
                "    for (int j = 0; j < lim; j++) t[j] = a * b;\n"
                "    y = t[3];\n"
                "  end\n"
                "endmodule\n",
            )
            self.assertEqual(_eps_r5_lim.get("top.y", {}).get("comb_fo4", 0.0), 0.0, _eps_r5_lim)

            # Multi-declarator positive control: pure read of earlier declarator folds cleanly.
            _r5_pos_src = (
                "module top #(parameter int K = 1) (\n"
                "  input logic [3:0] en, input logic [31:0] a, b, input logic [31:0] d[4],\n"
                "  output logic [31:0] y);\n"
                "  logic [31:0] t[4];\n"
                "  always_comb begin\n"
                "    int K = 2, z = K + 1;\n"
                "    for (int i = 0; i < 4; i++) t[i] = d[i];\n"
                "    t[3] = a * b;\n"
                "    if (en[0]) y = t[z]; else y = d[0];\n"
                "  end\n"
                "endmodule\n"
            )
            _rj_pos = json.loads(pyslang.syntax.SyntaxTree.fromText(_r5_pos_src).root.to_json())
            _lm_pos = {}
            ast_extract.walk_json_for_assignments(_rj_pos, _lm_pos, const_map={"K": 1})
            _sigs_pos = sorted(ast_extract.extract_signals(_lm_pos.get("y", {})))
            self.assertIn("t[3]", _sigs_pos, (_sigs_pos, _lm_pos))
            self.assertNotIn("t[z]", _sigs_pos, (_sigs_pos, _lm_pos))
            _eps_pos = self._eval_case(td, "r5_multi_pure_read.sv", _r5_pos_src)
            self.assertAlmostEqual(_eps_pos["top.y"]["comb_fo4"], 21.7, places=6, msg=_eps_pos["top.y"])


if __name__ == "__main__":
    unittest.main()
