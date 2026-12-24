#!/usr/bin/env python3
"""PR #2 Round 5 review regression suite (KEEP-24, KEEP-25, Verifier R1/R2)."""

import json
import logging
import os
import subprocess
import sys
import tempfile
import types
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
TESTS = os.path.dirname(os.path.abspath(__file__))

for _p in (SRC, TESTS):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import fo4_state
import hierarchy
import pyslang


def _run_lde_json(sv_files, top, extra_args=()):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r5_") as td:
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


class PR2ReviewRound5Test(unittest.TestCase):
    def _eval_case(self, td, fname, src, extra_args=()):
        sv = _write_file(os.path.join(td, fname), src)
        proc, data = _run_lde_json([sv], "top", extra_args=extra_args)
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

    def test_01_keep24_child_port_connections(self):
        with tempfile.TemporaryDirectory(prefix="lde_r5_k24_") as td:
            ctrl_21_6 = self._eval_case(
                td,
                "k24_ctrl_lit1.sv",
                "module xorm(input logic [31:0] a, b, output logic [31:0] o);\n"
                "  assign o = a ^ b;\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [3:0][31:0] t;\n"
                "  always_comb begin t = '0; t[1] = a * b; end\n"
                "  xorm u(.a(t[1]), .b(a), .o(y));\n"
                "endmodule\n",
            )
            self.assertAlmostEqual(ctrl_21_6["top.y"]["comb_fo4"], 21.6, places=6)
            self.assertTrue(any("Mul" in op for op in _stage_ops(ctrl_21_6["top.y"])))
            self.assertTrue(any("Xor" in op for op in _stage_ops(ctrl_21_6["top.y"])))

            for fname, src in (
                (
                    "k24_named_sized.sv",
                    "module rd(input logic [31:0] x, c, output logic [31:0] y);\n"
                    "  assign y = x ^ c;\n"
                    "endmodule\n"
                    "module top(input logic [31:0] a, b, output logic [31:0] y);\n"
                    "  logic [3:0][31:0] t;\n"
                    "  always_comb begin t = '0; t[2'd1] = a * b; end\n"
                    "  rd u_rd(.x(t[2'd1]), .c(a), .y(y));\n"
                    "endmodule\n",
                ),
                (
                    "k24_named_param.sv",
                    "module xorm(input logic [31:0] a, b, output logic [31:0] o);\n"
                    "  assign o = a ^ b;\n"
                    "endmodule\n"
                    "module top #(parameter int K = 1)(input logic [31:0] a, b, output logic [31:0] y);\n"
                    "  logic [3:0][31:0] t;\n"
                    "  always_comb begin t = '0; t[K] = a * b; end\n"
                    "  xorm u(.a(t[K]), .b(a), .o(y));\n"
                    "endmodule\n",
                ),
                (
                    "k24_positional_param.sv",
                    "module xorm(input logic [31:0] a, b, output logic [31:0] o);\n"
                    "  assign o = a ^ b;\n"
                    "endmodule\n"
                    "module top #(parameter int K = 1)(input logic [31:0] a, b, output logic [31:0] y);\n"
                    "  logic [3:0][31:0] t;\n"
                    "  always_comb begin t = '0; t[K] = a * b; end\n"
                    "  xorm u(t[K], a, y);\n"
                    "endmodule\n",
                ),
                (
                    "k24_ifgen_param.sv",
                    "module xorm(input logic [31:0] a, b, output logic [31:0] o);\n"
                    "  assign o = a ^ b;\n"
                    "endmodule\n"
                    "module top #(parameter int K = 1)(input logic [31:0] a, b, output logic [31:0] y);\n"
                    "  logic [3:0][31:0] t;\n"
                    "  always_comb begin t = '0; t[K] = a * b; end\n"
                    "  if (1) begin : g\n"
                    "    xorm u(.a(t[K]), .b(a), .o(y));\n"
                    "  end\n"
                    "endmodule\n",
                ),
            ):
                eps = self._eval_case(td, fname, src)
                self._assert_matches_ctrl(eps, ctrl_21_6, fname)

            # Concat connection parity (.a({t[K]}) vs literal .a({t[1]})).
            concat_ctrl = self._eval_case(
                td,
                "k24_concat_ctrl.sv",
                "module xorm(input logic [31:0] a, b, output logic [31:0] o);\n"
                "  assign o = a ^ b;\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [3:0][31:0] t;\n"
                "  always_comb begin t = '0; t[1] = a * b; end\n"
                "  xorm u(.a({t[1]}), .b(a), .o(y));\n"
                "endmodule\n",
            )
            concat_case = self._eval_case(
                td,
                "k24_concat_param.sv",
                "module xorm(input logic [31:0] a, b, output logic [31:0] o);\n"
                "  assign o = a ^ b;\n"
                "endmodule\n"
                "module top #(parameter int K = 1)(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [3:0][31:0] t;\n"
                "  always_comb begin t = '0; t[K] = a * b; end\n"
                "  xorm u(.a({t[K]}), .b(a), .o(y));\n"
                "endmodule\n",
            )
            self._assert_matches_ctrl(concat_case, concat_ctrl, "k24_concat_param.sv")
            self.assertAlmostEqual(concat_case["top.y"]["comb_fo4"], 21.6, places=6)

            # Struct member select parity.
            struct_ctrl = self._eval_case(
                td,
                "k24_struct_ctrl.sv",
                "module rd(input logic [31:0] x, c, output logic [31:0] y);\n"
                "  assign y = x ^ c;\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  typedef struct packed { logic [3:0][31:0] f; } st_t;\n"
                "  st_t s;\n"
                "  always_comb begin s = '0; s.f[1] = a * b; end\n"
                "  rd u(.x(s.f[1]), .c(a), .y(y));\n"
                "endmodule\n",
            )
            struct_case = self._eval_case(
                td,
                "k24_struct_sized.sv",
                "module rd(input logic [31:0] x, c, output logic [31:0] y);\n"
                "  assign y = x ^ c;\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  typedef struct packed { logic [3:0][31:0] f; } st_t;\n"
                "  st_t s;\n"
                "  always_comb begin s = '0; s.f[2'd1] = a * b; end\n"
                "  rd u(.x(s.f[2'd1]), .c(a), .y(y));\n"
                "endmodule\n",
            )
            self._assert_matches_ctrl(struct_case, struct_ctrl, "k24_struct_sized.sv")
            self.assertAlmostEqual(struct_case["top.y"]["comb_fo4"], 21.6, places=6)

            # Range select parity.
            rng_ctrl = self._eval_case(
                td,
                "k24_range_ctrl.sv",
                "module rd8(input logic [7:0] x, c, output logic [7:0] y);\n"
                "  assign y = x ^ c;\n"
                "endmodule\n"
                "module top(input logic [7:0] a, b, output logic [7:0] y);\n"
                "  logic [31:0] w;\n"
                "  always_comb begin w = '0; w[15:8] = a * b; end\n"
                "  rd8 u(.x(w[15:8]), .c(a), .y(y));\n"
                "endmodule\n",
            )
            rng_case = self._eval_case(
                td,
                "k24_range_sized.sv",
                "module rd8(input logic [7:0] x, c, output logic [7:0] y);\n"
                "  assign y = x ^ c;\n"
                "endmodule\n"
                "module top(input logic [7:0] a, b, output logic [7:0] y);\n"
                "  logic [31:0] w;\n"
                "  always_comb begin w = '0; w[5'd15:5'd8] = a * b; end\n"
                "  rd8 u(.x(w[5'd15:5'd8]), .c(a), .y(y));\n"
                "endmodule\n",
            )
            self._assert_matches_ctrl(rng_case, rng_ctrl, "k24_range_sized.sv")

            # Output port connected to indexed LHS read by parent.
            out_ctrl = self._eval_case(
                td,
                "k24_out_ctrl.sv",
                "module mulm(input logic [31:0] a, b, output logic [31:0] o);\n"
                "  assign o = a * b;\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [3:0][31:0] t;\n"
                "  mulm u(.a(a), .b(b), .o(t[1]));\n"
                "  assign y = t[1] ^ a;\n"
                "endmodule\n",
            )
            for fname, src in (
                (
                    "k24_out_sized.sv",
                    "module mulm(input logic [31:0] a, b, output logic [31:0] o);\n"
                    "  assign o = a * b;\n"
                    "endmodule\n"
                    "module top(input logic [31:0] a, b, output logic [31:0] y);\n"
                    "  logic [3:0][31:0] t;\n"
                    "  mulm u(.a(a), .b(b), .o(t[2'd1]));\n"
                    "  assign y = t[1] ^ a;\n"
                    "endmodule\n",
                ),
                (
                    "k24_out_param.sv",
                    "module mulm(input logic [31:0] a, b, output logic [31:0] o);\n"
                    "  assign o = a * b;\n"
                    "endmodule\n"
                    "module top #(parameter int K = 1)(input logic [31:0] a, b, output logic [31:0] y);\n"
                    "  logic [3:0][31:0] t;\n"
                    "  mulm u(.a(a), .b(b), .o(t[K]));\n"
                    "  assign y = t[K] ^ a;\n"
                    "endmodule\n",
                ),
            ):
                eps = self._eval_case(td, fname, src)
                self._assert_matches_ctrl(eps, out_ctrl, fname)

            # GenerateBlock shadow guard (a): same-block t[K] write and child port read stay consistent.
            gb_same = self._eval_case(
                td,
                "k24_gb_shadow_same.sv",
                "module xorm(input logic [31:0] a, b, output logic [31:0] o);\n"
                "  assign o = a ^ b;\n"
                "endmodule\n"
                "module top #(parameter int K = 1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [3:0][31:0] t;\n"
                "  assign t[1] = d;\n"
                "  if (1) begin : g\n"
                "    localparam int K = 2;\n"
                "    always_comb begin t[K] = a * b; end\n"
                "    xorm u(.a(t[K]), .b(a), .o(y));\n"
                "  end\n"
                "endmodule\n",
            )
            self.assertAlmostEqual(gb_same["top.y"]["comb_fo4"], 21.6, places=6, msg=gb_same["top.y"])
            self.assertTrue(any("Mul" in op for op in _stage_ops(gb_same["top.y"])), gb_same["top.y"])

            # GenerateBlock shadow guard (b): inner localparam K = 2 must not fold to outer parameter K = 1.
            gb_outer = self._eval_case(
                td,
                "k24_gb_shadow_outer.sv",
                "module xorm(input logic [31:0] a, b, output logic [31:0] o);\n"
                "  assign o = a ^ b;\n"
                "endmodule\n"
                "module top #(parameter int K = 1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [3:0][31:0] t;\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = a * b;\n"
                "  assign t[3] = d;\n"
                "  if (1) begin : g\n"
                "    localparam int K = 2;\n"
                "    xorm u(.a(t[K]), .b(a), .o(y));\n"
                "  end\n"
                "endmodule\n",
            )
            self.assertNotEqual(gb_outer["top.y"]["startpoint"], "top.d", gb_outer["top.y"])
            self.assertNotIn("top.t[1]", [s.get("signal") for s in gb_outer["top.y"]["stages"]], gb_outer["top.y"])

            # LoopGenerate genvar shadow guard: genvar K must not fold with module parameter K = 1.
            lg_shadow_src = (
                "module xorm(input logic [31:0] a, b, output logic [31:0] o);\n"
                "  assign o = a ^ b;\n"
                "endmodule\n"
                "module top #(parameter int K = 1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [3:0][31:0] t;\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = a * b;\n"
                "  assign t[3] = d;\n"
                "  for (genvar K = 2; K < 3; K++) begin : g\n"
                "    xorm u(.a(t[K]), .b(a), .o(y));\n"
                "  end\n"
                "endmodule\n"
            )
            lg_tree = pyslang.syntax.SyntaxTree.fromText(lg_shadow_src)
            lg_mod_json = json.loads(lg_tree.root.members[1].to_json())
            lg_ports, lg_insts = {}, []
            import ast_extract
            ast_extract.parse_module_interface(lg_mod_json, lg_ports, lg_insts)
            self.assertEqual(len(lg_insts), 1)
            self.assertIn("K", lg_insts[0]["gen_shadow"], lg_insts[0])

            # Direct mocked-elab getPortConnections unit test for hierarchy.py:368-369.
            saved_cm = dict(fo4_state._MODULE_CONST_MAPS)
            saved_active = set(fo4_state._PSIG_ACTIVE_DEFS)
            saved_psig_cm = dict(fo4_state._PSIG_CONST_MAPS)
            try:
                fo4_state._MODULE_CONST_MAPS.clear()
                fo4_state._PSIG_CONST_MAPS.clear()
                fo4_state._PSIG_ACTIVE_DEFS.clear()
                fo4_state._MODULE_CONST_MAPS["top"] = ({"K": 1}, {"K": (32, True)})

                syn_src = (
                    "module top #(parameter int K = 1)(input logic [3:0][31:0] t);\n"
                    "  wire [31:0] w0 = t[2'd1];\n"
                    "  wire [31:0] w1 = t[K];\n"
                    "endmodule\n"
                )
                syn_tree = pyslang.syntax.SyntaxTree.fromText(syn_src)
                top_mem = syn_tree.root.members
                expr_sized = top_mem[0].declarators[0].initializer.expr
                expr_param = top_mem[1].declarators[0].initializer.expr

                fake_conns = [
                    types.SimpleNamespace(
                        port=types.SimpleNamespace(name="x0", direction="In"),
                        getExpression=lambda e=expr_sized: types.SimpleNamespace(syntax=e),
                    ),
                    types.SimpleNamespace(
                        port=types.SimpleNamespace(name="x1", direction="In"),
                        getExpression=lambda e=expr_param: types.SimpleNamespace(syntax=e),
                    ),
                ]
                fake_child = types.SimpleNamespace(
                    name="u_rd",
                    getPortConnections=lambda: fake_conns,
                    body=None,
                )
                fake_body = types.SimpleNamespace(members=[fake_child])
                orig_get_child = hierarchy.get_elab_child
                hierarchy.get_elab_child = lambda _b, _n: fake_child
                try:
                    gmap = {}
                    hierarchy.build_hybrid_hierarchy(
                        "top", "top",
                        {"top": {}, "rd": {}},
                        {"top": {}, "rd": {"x0": "input", "x1": "input"}},
                        {"top": [{"name": "u_rd", "type": "rd", "connections": [], "has_wildcard": False, "in_generate": False, "gen_shadow": frozenset()}], "rd": []},
                        gmap, {}, fake_body, set(), logging.getLogger("test_r5"),
                    )
                finally:
                    hierarchy.get_elab_child = orig_get_child
                self.assertEqual(gmap["top.u_rd.x0"]["expr"]["identifier"]["text"], "top.t[1]", gmap)
                self.assertEqual(gmap["top.u_rd.x1"]["expr"]["identifier"]["text"], "top.t[1]", gmap)
            finally:
                fo4_state._MODULE_CONST_MAPS.clear()
                fo4_state._MODULE_CONST_MAPS.update(saved_cm)
                fo4_state._PSIG_CONST_MAPS.clear()
                fo4_state._PSIG_CONST_MAPS.update(saved_psig_cm)
                fo4_state._PSIG_ACTIVE_DEFS.clear()
                fo4_state._PSIG_ACTIVE_DEFS.update(saved_active)

            # Verifier R1 BLOCKING-1: EnumType/typedef/struct/localparam/proc shadowing.
            for fname, src in (
                (
                    "r1_typedef_enum_gb_port.sv",
                    "module xorm(input logic [31:0] a, b, output logic [31:0] o);\n"
                    "  assign o = a ^ b;\n"
                    "endmodule\n"
                    "module top #(parameter int K = 1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  logic [3:0][31:0] t;\n"
                    "  assign t[0] = d; assign t[1] = d; assign t[2] = a * b; assign t[3] = d;\n"
                    "  if (1) begin : g\n"
                    "    typedef enum int { K = 2 } e_t;\n"
                    "    xorm u(.a(t[K]), .b(a), .o(y));\n"
                    "  end\n"
                    "endmodule\n",
                ),
                (
                    "r1_var_enum_gb_port.sv",
                    "module xorm(input logic [31:0] a, b, output logic [31:0] o);\n"
                    "  assign o = a ^ b;\n"
                    "endmodule\n"
                    "module top #(parameter int K = 1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  logic [3:0][31:0] t;\n"
                    "  assign t[0] = d; assign t[1] = d; assign t[2] = a * b; assign t[3] = d;\n"
                    "  if (1) begin : g\n"
                    "    enum int { K = 2 } e;\n"
                    "    xorm u(.a(t[K]), .b(a), .o(y));\n"
                    "  end\n"
                    "endmodule\n",
                ),
                (
                    "r1_struct_enum_gb_port.sv",
                    "module xorm(input logic [31:0] a, b, output logic [31:0] o);\n"
                    "  assign o = a ^ b;\n"
                    "endmodule\n"
                    "module top #(parameter int K = 1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  logic [3:0][31:0] t;\n"
                    "  assign t[0] = d; assign t[1] = d; assign t[2] = a * b; assign t[3] = d;\n"
                    "  if (1) begin : g\n"
                    "    typedef struct packed { enum logic [1:0] { K = 2'd2 } f; } st_t;\n"
                    "    xorm u(.a(t[K]), .b(a), .o(y));\n"
                    "  end\n"
                    "endmodule\n",
                ),
                (
                    "r1_lp_enum_gb_port.sv",
                    "module xorm(input logic [31:0] a, b, output logic [31:0] o);\n"
                    "  assign o = a ^ b;\n"
                    "endmodule\n"
                    "module top #(parameter int K = 1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  logic [3:0][31:0] t;\n"
                    "  assign t[0] = d; assign t[1] = d; assign t[2] = a * b; assign t[3] = d;\n"
                    "  if (1) begin : g\n"
                    "    localparam enum int { K = 2 } P = K;\n"
                    "    xorm u(.a(t[K]), .b(a), .o(y));\n"
                    "  end\n"
                    "endmodule\n",
                ),
                (
                    "r1_assign_typedef_enum_gb.sv",
                    "module top #(parameter int K = 1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  logic [3:0][31:0] t;\n"
                    "  assign t[0] = d; assign t[1] = d; assign t[2] = a * b; assign t[3] = d;\n"
                    "  if (1) begin : g\n"
                    "    typedef enum int { K = 2 } e_t;\n"
                    "    assign y = t[K] ^ a;\n"
                    "  end\n"
                    "endmodule\n",
                ),
                (
                    "r1_proc_enum_shadow.sv",
                    "module top(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  logic [3:0][31:0] t;\n"
                    "  assign t[0] = d; assign t[1] = d; assign t[2] = a * b; assign t[3] = d;\n"
                    "  always_comb begin\n"
                    "    int K = 1;\n"
                    "    begin\n"
                    "      enum int { K = 2 } e;\n"
                    "      y = t[K] ^ a;\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                ),
            ):
                eps = self._eval_case(td, fname, src)
                self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 21.6, places=6, msg=(fname, eps["top.y"]))
                self.assertTrue(any("Mul" in op for op in _stage_ops(eps["top.y"])), (fname, eps["top.y"]))

            # Nested GenerateBlock enum shadow does not leak outside enclosing block.
            nested_enum = self._eval_case(
                td,
                "r1_nested_gen_enum_and_plain_assign.sv",
                "module xorm(input logic [31:0] a, b, output logic [31:0] o);\n"
                "  assign o = a ^ b;\n"
                "endmodule\n"
                "module top #(parameter int K = 1)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y1, y2);\n"
                "  logic [3:0][31:0] t;\n"
                "  assign t[0] = d; assign t[1] = d; assign t[2] = a * b; assign t[3] = d;\n"
                "  if (1) begin : g\n"
                "    typedef enum int { K = 2 } e_t;\n"
                "    if (1) begin : g2\n"
                "      xorm u1(.a(t[K]), .b(a), .o(y1));\n"
                "    end\n"
                "  end\n"
                "  xorm u2(.a(t[K]), .b(a), .o(y2));\n"
                "endmodule\n",
            )
            self.assertAlmostEqual(nested_enum["top.y1"]["comb_fo4"], 21.6, places=6, msg=nested_enum)
            self.assertAlmostEqual(nested_enum["top.y2"]["comb_fo4"], 1.6, places=6, msg=nested_enum)

            # Verifier R2 BLOCKING-1a / BLOCKING-1b: unrollable LoopGenerate & W31 localparam enum shadowing.
            for fname, src in (
                (
                    "r2_lg_typedef_enum_assign.sv",
                    "module top #(parameter int K = 1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  logic [3:0][31:0] t;\n"
                    "  assign t[0] = d; assign t[1] = d; assign t[2] = a * b; assign t[3] = d;\n"
                    "  for (genvar i = 0; i < 1; i++) begin : g\n"
                    "    typedef enum int { K = 2 } e_t;\n"
                    "    assign y = t[K] ^ a;\n"
                    "  end\n"
                    "endmodule\n",
                ),
                (
                    "r2_lg_var_enum_assign.sv",
                    "module top #(parameter int K = 1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  logic [3:0][31:0] t;\n"
                    "  assign t[0] = d; assign t[1] = d; assign t[2] = a * b; assign t[3] = d;\n"
                    "  for (genvar i = 0; i < 1; i++) begin : g\n"
                    "    enum int { K = 2 } e;\n"
                    "    assign y = t[K] ^ a;\n"
                    "  end\n"
                    "endmodule\n",
                ),
                (
                    "r2_lg_lp_enum_assign.sv",
                    "module top #(parameter int K = 1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  logic [3:0][31:0] t;\n"
                    "  assign t[0] = d; assign t[1] = d; assign t[2] = a * b; assign t[3] = d;\n"
                    "  for (genvar i = 0; i < 1; i++) begin : g\n"
                    "    localparam enum int { K = 2 } P = K;\n"
                    "    assign y = t[K] ^ a;\n"
                    "  end\n"
                    "endmodule\n",
                ),
                (
                    "r2_lg_w31v_typedef_enum.sv",
                    "module top #(parameter int K = 1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  logic [3:0][31:0] t;\n"
                    "  assign t[0] = d; assign t[1] = d; assign t[2] = a * b; assign t[3] = d;\n"
                    "  for (genvar i = 0; i < 1; i++) begin : g\n"
                    "    typedef enum int { K = 2 } e_t;\n"
                    "    localparam int N = i + 1;\n"
                    "    assign y = t[K] ^ a;\n"
                    "  end\n"
                    "endmodule\n",
                ),
                (
                    "r2_gb_w31v_enum_var_lp_P.sv",
                    "module top #(parameter int K = 1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  logic [3:0][31:0] t;\n"
                    "  assign t[0] = d; assign t[1] = d; assign t[2] = a * b; assign t[3] = d;\n"
                    "  if (1) begin : g\n"
                    "    enum int { K = 2 } e;\n"
                    "    localparam int P = K;\n"
                    "    for (genvar j = 0; j < P; j++) begin : g2\n"
                    "      assign y = t[P] ^ a;\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                ),
                (
                    "r2_lg_typedef_enum_lp_P.sv",
                    "module top #(parameter int K = 1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  logic [3:0][31:0] t;\n"
                    "  assign t[0] = d; assign t[1] = d; assign t[2] = a * b; assign t[3] = d;\n"
                    "  for (genvar i = 0; i < 1; i++) begin : g\n"
                    "    typedef enum int { K = 2 } e_t;\n"
                    "    localparam int P = K;\n"
                    "    assign y = t[P] ^ a;\n"
                    "  end\n"
                    "endmodule\n",
                ),
            ):
                eps = self._eval_case(td, fname, src)
                self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 21.6, places=6, msg=(fname, eps["top.y"]))
                self.assertTrue(any("Mul" in op for op in _stage_ops(eps["top.y"])), (fname, eps["top.y"]))

            # Verifier R2 NOTE-1: GenvarDeclaration identifier extraction in _gen_direct_decl_names.
            gv_rj = json.loads(
                pyslang.syntax.SyntaxTree.fromText(
                    "module top;\n  if (1) begin : g\n    genvar K, M;\n  end\nendmodule\n"
                ).root.to_json()
            )
            gv_mems = gv_rj["members"][0]["block"]["members"]
            self.assertEqual(ast_extract._gen_direct_decl_names(gv_mems), {"K", "M"})

    def test_02_keep25_instance_param_overrides(self):
        with tempfile.TemporaryDirectory(prefix="lde_r5_k25_") as td:
            # Read override: P defaults to 1, instance overrides P=2 where t[2]=a*b.
            rd_ov = self._eval_case(
                td,
                "k25_read_override.sv",
                "module ch #(parameter int P = 1)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = a * b;\n"
                "  assign t[3] = d;\n"
                "  assign y = t[P] ^ a;\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  ch #(.P(2)) u(.a, .b, .d, .y);\n"
                "endmodule\n",
            )
            self.assertAlmostEqual(rd_ov["top.u.y"]["comb_fo4"], 21.6, places=6, msg=rd_ov)
            self.assertAlmostEqual(rd_ov["top.y"]["comb_fo4"], 21.6, places=6, msg=rd_ov)
            self.assertTrue(any("Mul" in op for op in _stage_ops(rd_ov["top.u.y"])))
            self.assertTrue(any("Xor" in op for op in _stage_ops(rd_ov["top.u.y"])))

            # Write two-parameter override: A=0, B=0 defaults; instance overrides A=1, B=2.
            wr_ov = self._eval_case(
                td,
                "k25_write_two_params.sv",
                "module ch #(parameter int A = 0, parameter int B = 0)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] t [4];\n"
                "  assign t[A] = a * b;\n"
                "  assign t[B] = t[A] + d;\n"
                "  assign y = t[B];\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  ch #(.A(1), .B(2)) u(.a, .b, .d, .y);\n"
                "endmodule\n",
            )
            self.assertAlmostEqual(wr_ov["top.y"]["comb_fo4"], 30.0, places=6, msg=wr_ov)
            self.assertIn("top.u.t[1]", wr_ov, wr_ov)
            self.assertIn("top.u.t[2]", wr_ov, wr_ov)
            self.assertNotIn("top.u.t[0]", wr_ov, wr_ov)

            # Register naming override: K defaults to 1, instance overrides K=2.
            reg_ov = self._eval_case(
                td,
                "k25_reg_override.sv",
                "module ch #(parameter int K = 1)(\n"
                "  input logic clk, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] q [4];\n"
                "  always_ff @(posedge clk) begin\n"
                "    q[1] <= d;\n"
                "    q[K] <= a * b;\n"
                "  end\n"
                "  assign y = q[K] ^ q[1];\n"
                "endmodule\n"
                "module top(input logic clk, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  ch #(.K(2)) u(.clk, .a, .b, .d, .y);\n"
                "endmodule\n",
            )
            self.assertAlmostEqual(reg_ov["top.u.q[2]_dpin"]["comb_fo4"], 20.0, places=6, msg=reg_ov)
            self.assertAlmostEqual(reg_ov["top.y"]["comb_fo4"], 1.6, places=6, msg=reg_ov)
            self.assertNotEqual(reg_ov.get("top.u.q[1]_dpin", {}).get("comb_fo4", 0.0), 20.0, reg_ov)

            # Dual heterogeneous instances: u1(P=1 -> 1.6) and u2(P=2 -> 21.6).
            dual = self._eval_case(
                td,
                "k25_dual_instances.sv",
                "module ch #(parameter int P = 1)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = a * b;\n"
                "  assign t[3] = d;\n"
                "  assign y = t[P] ^ a;\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic [31:0] y1, y2);\n"
                "  ch #(.P(1)) u1(.a, .b, .d, .y(y1));\n"
                "  ch #(.P(2)) u2(.a, .b, .d, .y(y2));\n"
                "endmodule\n",
            )
            self.assertAlmostEqual(dual["top.y1"]["comb_fo4"], 1.6, places=6, msg=dual)
            self.assertAlmostEqual(dual["top.y2"]["comb_fo4"], 21.6, places=6, msg=dual)

            # Derived header parameter (Q = P + 1) and derived body localparam (L = P + 1).
            derived_hdr = self._eval_case(
                td,
                "k25_derived_hdr.sv",
                "module ch #(parameter int P = 1, parameter int Q = P + 1)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d; assign t[1] = d; assign t[2] = d; assign t[3] = a * b;\n"
                "  assign y = t[Q] ^ a;\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  ch #(.P(2)) u(.a, .b, .d, .y);\n"
                "endmodule\n",
            )
            self.assertAlmostEqual(derived_hdr["top.y"]["comb_fo4"], 21.6, places=6, msg=derived_hdr)

            derived_lp = self._eval_case(
                td,
                "k25_derived_lp.sv",
                "module ch #(parameter int P = 1)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  localparam int L = P + 1;\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d; assign t[1] = d; assign t[2] = d; assign t[3] = a * b;\n"
                "  assign y = t[L] ^ a;\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  ch #(.P(2)) u(.a, .b, .d, .y);\n"
                "endmodule\n",
            )
            self.assertAlmostEqual(derived_lp["top.y"]["comb_fo4"], 21.6, places=6, msg=derived_lp)

            # Function inside overridden child referencing header parameter P.
            fn_ov = self._eval_case(
                td,
                "k25_fn_override.sv",
                "module ch #(parameter int P = 1)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] t [4];\n"
                "  function automatic logic [31:0] pick(input logic [31:0] x [4]);\n"
                "    return x[P];\n"
                "  endfunction\n"
                "  assign t[0] = d; assign t[1] = d; assign t[2] = a * b; assign t[3] = d;\n"
                "  assign y = pick(t) ^ a;\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  ch #(.P(2)) u(.a, .b, .d, .y);\n"
                "endmodule\n",
            )
            self.assertAlmostEqual(fn_ov["top.y"]["comb_fo4"], 21.6, places=6, msg=fn_ov)

            # Override to unknown 4'bxxxx must not fall back to default P=1 (d).
            x_ov = self._eval_case(
                td,
                "k25_x_override.sv",
                "module ch #(parameter logic [3:0] P = 4'd1)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d; assign t[1] = d; assign t[2] = a * b; assign t[3] = d;\n"
                "  assign y = t[P] ^ a;\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  ch #(.P(4'bxxxx)) u(.a, .b, .d, .y);\n"
                "endmodule\n",
            )
            self.assertAlmostEqual(x_ov["top.y"]["comb_fo4"], 21.6, places=6, msg=x_ov)

            # Top-level CLI -G override: P defaults to 1, overridden to 2.
            cli_ov = self._eval_case(
                td,
                "k25_cli_g_override.sv",
                "module top #(parameter int P = 1)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d; assign t[1] = d; assign t[2] = a * b; assign t[3] = d;\n"
                "  assign y = t[P] ^ a;\n"
                "endmodule\n",
                extra_args=("-G", "P=2"),
            )
            self.assertAlmostEqual(cli_ov["top.y"]["comb_fo4"], 21.6, places=6, msg=cli_ov)

    def test_03_keep24_and_keep25_combined_hierarchy(self):
        with tempfile.TemporaryDirectory(prefix="lde_r5_comb_") as td:
            # 3-level plain hierarchy.
            plain_3 = self._eval_case(
                td,
                "comb_plain_3lvl.sv",
                "module rd(input logic [31:0] x, c, output logic [31:0] y);\n"
                "  assign y = x ^ c;\n"
                "endmodule\n"
                "module ch #(parameter int P = 1)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [3:0][31:0] t;\n"
                "  always_comb begin t = '0; t[P] = a * b; end\n"
                "  rd u_rd(.x(t[P]), .c(a), .y(y));\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  ch #(.P(2)) u_ch(.a, .b, .d, .y);\n"
                "endmodule\n",
            )
            self.assertAlmostEqual(plain_3["top.y"]["comb_fo4"], 21.6, places=6, msg=plain_3)
            self.assertTrue(any("Mul" in op for op in _stage_ops(plain_3["top.y"])))
            self.assertTrue(any("Xor" in op for op in _stage_ops(plain_3["top.y"])))

            # 3-level generate-nested hierarchy.
            gen_3 = self._eval_case(
                td,
                "comb_gen_3lvl.sv",
                "module rd(input logic [31:0] x, c, output logic [31:0] y);\n"
                "  assign y = x ^ c;\n"
                "endmodule\n"
                "module ch #(parameter int P = 1)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [3:0][31:0] t;\n"
                "  always_comb begin t = '0; t[P] = a * b; end\n"
                "  rd u_rd(.x(t[P]), .c(a), .y(y));\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  if (1) begin : g\n"
                "    ch #(.P(2)) u_ch(.a, .b, .d, .y);\n"
                "  end\n"
                "endmodule\n",
            )
            self.assertAlmostEqual(gen_3["top.y"]["comb_fo4"], 21.6, places=6, msg=gen_3)
            self.assertTrue(any("Mul" in op for op in _stage_ops(gen_3["top.y"])))
            self.assertTrue(any("Xor" in op for op in _stage_ops(gen_3["top.y"])))

            # Dual heterogeneous 3-level instances.
            dual_3 = self._eval_case(
                td,
                "comb_dual_3lvl.sv",
                "module rd(input logic [31:0] x, c, output logic [31:0] y);\n"
                "  assign y = x ^ c;\n"
                "endmodule\n"
                "module ch #(parameter int P = 1)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [3:0][31:0] t;\n"
                "  always_comb begin t = '0; t[1] = d; t[2] = a * b; end\n"
                "  rd u_rd(.x(t[P]), .c(a), .y(y));\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic [31:0] y1, y2);\n"
                "  ch #(.P(1)) u1(.a, .b, .d, .y(y1));\n"
                "  ch #(.P(2)) u2(.a, .b, .d, .y(y2));\n"
                "endmodule\n",
            )
            self.assertAlmostEqual(dual_3["top.y1"]["comb_fo4"], 1.6, places=6, msg=dual_3)
            self.assertAlmostEqual(dual_3["top.y2"]["comb_fo4"], 21.6, places=6, msg=dual_3)


if __name__ == "__main__":
    unittest.main()
