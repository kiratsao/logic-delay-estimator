#!/usr/bin/env python3
"""PR #2 Round 26 review regression suite (KEEP-81, KEEP-82, KEEP-83, KEEP-84)."""

import json
import os
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
TESTS = os.path.join(ROOT, "tests")
for _p in (SRC, TESTS):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import ast_extract
import const_eval
import test_pr2_review_round23 as r23
import test_pr2_review_round24 as r24
import test_pr2_review_round25 as r25
import utils


def _run_sv_json(sv_text, top="top", extra_args=(), env_extra=None, timeout_s=60):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r26_") as td:
        fp = os.path.join(td, "design.sv")
        with open(fp, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(sv_text)
        return r25._run_lde_json([fp], top, extra_args=extra_args, env_extra=env_extra, timeout_s=timeout_s)


def _run_sv_cache(sv_text, top="top", timeout_s=60):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r26c_") as td:
        fp = os.path.join(td, "design.sv")
        with open(fp, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(sv_text)
        return r25._run_lde_cache(fp, top=top, timeout_s=timeout_s)


SV_K81 = """\
module top(input logic [31:0] a, b, output logic [31:0] y);
  logic [31:0] m; assign m = a * b;
  function automatic logic [31:0] f(input logic [31:0] x);
    logic [31:0] r;
    if (r[3:0] >= 4'd5) r[3:0] = r[3:0] + x[3:0];
    r = r + 32'd1;
    return r;
  endfunction
  assign y = f(m);
endmodule
"""

SV_K81_NOSLICE = """\
module top(input logic [31:0] a, b, output logic [31:0] y);
  logic [31:0] m; assign m = a * b;
  function automatic logic [31:0] f(input logic [31:0] x);
    logic [31:0] r;
    if (r >= 32'd5) r = r + x;
    r = r + 32'd1;
    return r;
  endfunction
  assign y = f(m);
endmodule
"""

SV_K81_INIT_ZERO = """\
module top(input logic [31:0] a, b, output logic [31:0] y);
  logic [31:0] m; assign m = a * b;
  function automatic logic [31:0] f(input logic [31:0] x);
    logic [31:0] r = 32'd0;
    if (r[3:0] >= 4'd5) r[3:0] = r[3:0] + x[3:0];
    r = r + 32'd1;
    return r;
  endfunction
  assign y = f(m);
endmodule
"""

SV_K81_UNINIT_LOOP = """\
module top(input logic [31:0] a, b, output logic [31:0] y);
  logic [31:0] m; assign m = a * b;
  function automatic logic [31:0] f(input logic [31:0] x);
    logic [31:0] r;
    for (int i = 0; i < 4; i++) begin
      if (r[3:0] >= 4'd5) r[3:0] = r[3:0] + x[3:0];
      r = r + 32'd1;
    end
    return r;
  endfunction
  assign y = f(m);
endmodule
"""

_K82_STMTS = (
    "m[0][3 +: 5] = m[0][0 +: 5] + c[0 +: 5];",
    "if (b[1]) m[1][0 +: 5] = m[0][3 +: 5] + c[1 +: 5];",
    "if (b[2]) m[0][0 +: 5] = m[1][0 +: 5] + c[2 +: 5];",
    "if (b[3]) m[1][3 +: 5] = m[1][0 +: 5] + c[3 +: 5];",
    "if (b[4]) m[2][0 +: 5] = m[1][3 +: 5] + c[4 +: 5];",
    "m[1][0 +: 5] = m[2][0 +: 5] + c[5 +: 5];",
    "if (b[6]) m[2][3 +: 5] = m[2][0 +: 5] + c[6 +: 5];",
    "if (b[7]) m[3][0 +: 5] = m[2][3 +: 5] + c[7 +: 5];",
    "if (b[8]) m[2][0 +: 5] = m[3][0 +: 5] + c[8 +: 5];",
    "if (b[9]) m[3][3 +: 5] = m[3][0 +: 5] + c[9 +: 5];",
    "m[4][0 +: 5] = m[3][3 +: 5] + c[10 +: 5];",
    "if (b[11]) m[3][0 +: 5] = m[4][0 +: 5] + c[11 +: 5];",
    "if (b[12]) m[4][3 +: 5] = m[4][0 +: 5] + c[12 +: 5];",
)

SV_K82 = (
    "module top(input logic clk, input logic [31:0] a, b, c, d, e, "
    "input logic [1:0] idx, jdx, kdx, input logic [2:0] jj, kk, "
    "input logic [7:0] q [0:15], output logic [7:0] y0, output logic [4:0] z0);\n"
    "  logic [15:0][7:0] m;\n"
    "  always_comb begin\n"
    "    for (int i = 0; i < 16; i++) m[i] = q[i];\n"
    + "\n".join("    " + s for s in _K82_STMTS)
    + "\n  end\n"
    "  assign y0 = m[0];\n"
    "  assign z0 = m[4][3 +: 5];\n"
    "endmodule\n"
)

SV_K82_REV = (
    "module top(input logic clk, input logic [31:0] a, b, c, d, e, "
    "input logic [1:0] idx, jdx, kdx, input logic [2:0] jj, kk, "
    "input logic [7:0] q [0:15], output logic [7:0] y0, output logic [4:0] z0);\n"
    "  logic [15:0][7:0] m;\n"
    "  always_comb begin\n"
    "    for (int i = 0; i < 16; i++) m[i] = q[i];\n"
    + "\n".join("    " + s for s in reversed(_K82_STMTS))
    + "\n  end\n"
    "  assign y0 = m[0];\n"
    "  assign z0 = m[4][3 +: 5];\n"
    "endmodule\n"
)

SV_K82_14 = """\
module top(input logic clk, input logic [31:0] a, b, c, d, e, input logic [1:0] idx, jdx, kdx, input logic [2:0] jj, kk, input logic [7:0] q [0:15], output logic [7:0] y0, output logic [4:0] z0);
  logic [15:0][7:0] m;
  always_comb begin
    for (int i = 0; i < 16; i++) m[i] = q[i];
    m[0][3 +: 5] = m[0][0 +: 5] + c[0 +: 5];
    if (b[1]) m[1][0 +: 5] = m[0][3 +: 5] + c[1 +: 5];
    if (b[2]) m[0][0 +: 5] = m[1][0 +: 5] + c[2 +: 5];
    if (b[3]) m[1][3 +: 5] = m[1][0 +: 5] + c[3 +: 5];
    if (b[4]) m[2][0 +: 5] = m[1][3 +: 5] + c[4 +: 5];
    m[1][0 +: 5] = m[2][0 +: 5] + c[5 +: 5];
    if (b[6]) m[2][3 +: 5] = m[2][0 +: 5] + c[6 +: 5];
    if (b[7]) m[3][0 +: 5] = m[2][3 +: 5] + c[7 +: 5];
    if (b[8]) m[2][0 +: 5] = m[3][0 +: 5] + c[8 +: 5];
    if (b[9]) m[3][3 +: 5] = m[3][0 +: 5] + c[9 +: 5];
    m[4][0 +: 5] = m[3][3 +: 5] + c[10 +: 5];
    if (b[11]) m[3][0 +: 5] = m[4][0 +: 5] + c[11 +: 5];
    if (b[12]) m[4][3 +: 5] = m[4][0 +: 5] + c[12 +: 5];
    if (b[13]) m[5][0 +: 5] = m[4][3 +: 5] + c[13 +: 5];
    if (b[14]) m[4][0 +: 5] = m[5][0 +: 5] + c[14 +: 5];
    if (b[15]) m[5][3 +: 5] = m[5][0 +: 5] + c[15 +: 5];
    if (b[16]) m[6][0 +: 5] = m[5][3 +: 5] + c[16 +: 5];
    m[6][3 +: 5] = m[6][0 +: 5] + c[17 +: 5];
  end
  assign y0 = m[0];
  assign z0 = m[6][3 +: 5];
endmodule
"""

SV_K82_STRUCT = """\
module top(input logic clk, input logic [31:0] b, c, input logic [7:0] q [0:15], output logic [7:0] y0, output logic [4:0] z0);
  typedef struct packed { logic [15:0][7:0] m; } st_t;
  st_t st;
  always_comb begin
    for (int i = 0; i < 16; i++) st.m[i] = q[i];
    st.m[0][3 +: 5] = st.m[0][0 +: 5] + c[0 +: 5];
    if (b[1]) st.m[1][0 +: 5] = st.m[0][3 +: 5] + c[1 +: 5];
    if (b[2]) st.m[0][0 +: 5] = st.m[1][0 +: 5] + c[2 +: 5];
    if (b[3]) st.m[1][3 +: 5] = st.m[1][0 +: 5] + c[3 +: 5];
    if (b[4]) st.m[2][0 +: 5] = st.m[1][3 +: 5] + c[4 +: 5];
    st.m[1][0 +: 5] = st.m[2][0 +: 5] + c[5 +: 5];
    if (b[6]) st.m[2][3 +: 5] = st.m[2][0 +: 5] + c[6 +: 5];
    if (b[7]) st.m[3][0 +: 5] = st.m[2][3 +: 5] + c[7 +: 5];
    if (b[8]) st.m[2][0 +: 5] = st.m[3][0 +: 5] + c[8 +: 5];
    if (b[9]) st.m[3][3 +: 5] = st.m[3][0 +: 5] + c[9 +: 5];
    st.m[4][0 +: 5] = st.m[3][3 +: 5] + c[10 +: 5];
    if (b[11]) st.m[3][0 +: 5] = st.m[4][0 +: 5] + c[11 +: 5];
    if (b[12]) st.m[4][3 +: 5] = st.m[4][0 +: 5] + c[12 +: 5];
  end
  assign y0 = st.m[0];
  assign z0 = st.m[4][3 +: 5];
endmodule
"""

SV_K82_PSTRUCT_REG = """\
module top(input logic clk, input logic [31:0] b, c, input logic [7:0] q [0:15], output logic [7:0] y0, output logic [4:0] z1);
  typedef struct packed { logic [7:0] f; } s_t;
  s_t [15:0] m;
  always_comb begin
    for (int i = 0; i < 16; i++) m[i].f = q[i];
    m[0].f[3 +: 5] = m[0].f[0 +: 5] + c[0 +: 5];
    if (b[1]) m[1].f[0 +: 5] = m[0].f[3 +: 5] + c[1 +: 5];
    if (b[2]) m[0].f[0 +: 5] = m[1].f[0 +: 5] + c[2 +: 5];
    if (b[3]) m[1].f[3 +: 5] = m[1].f[0 +: 5] + c[3 +: 5];
    if (b[4]) m[2].f[0 +: 5] = m[1].f[3 +: 5] + c[4 +: 5];
    m[1].f[0 +: 5] = m[2].f[0 +: 5] + c[5 +: 5];
    if (b[6]) m[2].f[3 +: 5] = m[2].f[0 +: 5] + c[6 +: 5];
    if (b[7]) m[3].f[0 +: 5] = m[2].f[3 +: 5] + c[7 +: 5];
    if (b[8]) m[2].f[0 +: 5] = m[3].f[0 +: 5] + c[8 +: 5];
    if (b[9]) m[3].f[3 +: 5] = m[3].f[0 +: 5] + c[9 +: 5];
    m[4].f[0 +: 5] = m[3].f[3 +: 5] + c[10 +: 5];
    if (b[11]) m[3].f[0 +: 5] = m[4].f[0 +: 5] + c[11 +: 5];
    if (b[12]) m[4].f[3 +: 5] = m[4].f[0 +: 5] + c[12 +: 5];
  end
  logic [4:0] z1_q;
  always_ff @(posedge clk) z1_q <= m[4].f[3 +: 5];
  assign y0 = m[0].f;
  assign z1 = z1_q;
endmodule
"""

SV_K84 = """\
module top(input logic clk, input logic [31:0] a, b, c, d, e, input logic [1:0] idx, jdx, kdx, input logic [2:0] jj, kk, input logic [7:0] q [0:15], output logic [7:0] y0, output logic [3:0] z0);
  logic [3:0][7:0] m;
  always_comb begin
    m[0] = q[0];
    m[1] = q[1];
    m[2] = q[2];
    m[3] = q[3];
    if (b[0]) m[idx][7] = m[0][kk] ^ c[0 +: 1];
    if (b[1]) m[idx][4] = m[0][1] ^ c[1 +: 1];
    m[idx][7] = m[jdx][0] ^ c[2 +: 1];
    if (b[3]) m[idx][6] = m[0][1] ^ c[3 +: 1];
    m[idx][0] = m[2][kk] | c[4 +: 1];
  end
  logic [7:0] y0_q;
  always_ff @(posedge clk) y0_q <= m[jdx];
  assign y0 = y0_q;
  logic [3:0] z0_q;
  always_ff @(posedge clk) z0_q <= m[2][2 +: 4];
  assign z0 = z0_q;
endmodule
"""

SV_K84_LATE = """\
module top(input logic [31:0] a, b, input logic d, output logic [7:0] y);
  logic [1:0] idx; assign idx = a[1:0] * b[1:0];
  logic [3:0][7:0] m;
  always_comb begin
    for (int i = 0; i < 4; i++) m[i] = 8'd0;
    m[idx][7] = d;
  end
  assign y = m[0];
endmodule
"""

SV_K84_STATIC = """\
module top(input logic d, output logic [7:0] y);
  logic [3:0][7:0] m;
  always_comb begin
    for (int i = 0; i < 4; i++) m[i] = 8'd0;
    for (int i = 0; i < 4; i++) m[i][7] = d;
  end
  assign y = m[0];
endmodule
"""

SV_K84_VARIANTS = """\
module top(input logic [1:0] idx, jdx, input logic [3:0] d, output logic y0, output logic [3:0] y1, y2, output logic y3, y4);
  typedef struct packed { logic [7:0] f; } s_t;
  logic [3:0][7:0] m;
  s_t [3:0] s;
  logic [3:0][3:0][7:0] m3;
  always_comb begin
    for (int i = 0; i < 4; i++) begin
      m[i] = 8'd0;
      s[i].f = 8'd0;
      for (int j = 0; j < 4; j++) m3[i][j] = 8'd0;
    end
    m[idx][3:0] = d;
    m[idx][2+:4] = d;
    s[idx].f[7] = d[0];
    m3[idx][jdx][7] = d[1];
  end
  assign y0 = m[0][0];
  assign y1 = m[0][3:0];
  assign y2 = m[0][2+:4];
  assign y3 = s[0].f[7];
  assign y4 = m3[0][0][7];
endmodule
"""


class TestPR2ReviewRound26(unittest.TestCase):
    def test_01_keep81_uninit_local_not_folded(self):
        uninit = {
            "kind": "IntegerLiteralExpression",
            "literal": {"kind": "IntegerLiteral", "text": "0"},
            "__uninit_decl": True,
            "__decl_width": 32,
        }
        plain = {
            "kind": "IntegerLiteralExpression",
            "literal": {"kind": "IntegerLiteral", "text": "0"},
        }
        esel = {
            "kind": "ArtificialExprSelect",
            "expr": uninit,
            "selectors": [{
                "kind": "ElementSelect",
                "selector": {
                    "kind": "SimpleRangeSelect",
                    "left": {"kind": "IntegerLiteralExpression", "literal": {"text": "3"}},
                    "right": {"kind": "IntegerLiteralExpression", "literal": {"text": "0"}},
                },
            }],
        }
        self.assertIsNone(const_eval._eval_const_int(uninit))
        self.assertIsNone(const_eval._sv_parse_lit(uninit))
        self.assertIsNone(const_eval._eval_const_expr_select(esel))
        self.assertIsNone(ast_extract._fast_plain_lit_info(uninit))
        self.assertEqual(const_eval._eval_const_int(plain), 0)
        self.assertEqual(const_eval._sv_parse_lit(plain), (0, 32, True))
        self.assertEqual(ast_extract._fast_plain_lit_info(plain), (0, 32, True))

        for sv, expected_y in (
            (SV_K81, 35.7),
            (SV_K81_NOSLICE, 41.7),
            (SV_K81_INIT_ZERO, 35.7),
            (SV_K81_UNINIT_LOOP, 82.8),
        ):
            proc, data, _ = _run_sv_json(sv)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = r25._ep_delays(data)
            self.assertIn("top.y", eps)
            self.assertAlmostEqual(eps["top.y"], expected_y, places=4)

    def test_02_keep82_overlapping_slice_chains(self):
        p_fwd, d_fwd, _ = _run_sv_json(SV_K82)
        p_rev, d_rev, _ = _run_sv_json(SV_K82_REV)
        self.assertEqual(p_fwd.returncode, 0, p_fwd.stderr)
        self.assertEqual(p_rev.returncode, 0, p_rev.stderr)
        eps_fwd = r25._ep_delays(d_fwd)
        eps_rev = r25._ep_delays(d_rev)
        self.assertGreaterEqual(eps_fwd["top.z0"], 65.9)
        self.assertGreaterEqual(eps_fwd["top.y0"], 65.9)
        self.assertAlmostEqual(eps_fwd["top.y0"], eps_rev["top.y0"], places=4)
        self.assertAlmostEqual(eps_fwd["top.z0"], eps_rev["top.z0"], places=4)

        p14, d14, _ = _run_sv_json(SV_K82_14)
        self.assertEqual(p14.returncode, 0, p14.stderr)
        eps14 = r25._ep_delays(d14)
        self.assertGreaterEqual(eps14["top.z0"], 95.0)

        pst, dst, _ = _run_sv_json(SV_K82_STRUCT)
        self.assertEqual(pst.returncode, 0, pst.stderr)
        eps_st = r25._ep_delays(dst)
        self.assertGreaterEqual(eps_st["top.z0"], 67.6)
        self.assertGreaterEqual(eps_st["top.y0"], 69.3)

        preg, dreg, _ = _run_sv_json(SV_K82_PSTRUCT_REG)
        self.assertEqual(preg.returncode, 0, preg.stderr)
        eps_reg = r25._ep_delays(dreg)
        self.assertGreaterEqual(eps_reg["top.z1_q_dpin"], 75.3)

        for iters in (6, 8):
            pk, dk, dtk = _run_sv_json(r25._gen_k75r(iters))
            self.assertEqual(pk.returncode, 0, pk.stderr)
            self.assertLess(dtk, 5.0, f"k75r({iters}) took {dtk:.2f}s")
            self.assertGreater(r25._ep_delays(dk)["top.y"], 150.0)

        px, dx, dtx = _run_sv_json(r24._gen_k69_res(64, 256))
        self.assertEqual(px.returncode, 0, px.stderr)
        self.assertLess(dtx, 10.0, f"cross64 took {dtx:.2f}s")
        eps_x = r25._ep_delays(dx)
        self.assertAlmostEqual(eps_x["top.y"], 581.6, places=4)
        self.assertAlmostEqual(eps_x["top.z"], 581.6, places=4)

    def test_03_keep83_hold_parent_active_token(self):
        pref = utils.prefix_identifiers(
            {"kind": "ArtificialMux", "__opt_hold_parent": "s[0].f", "__opt_is_hold_parent": "s[0].f",
             "branches": [], "selects": []},
            "u",
        )
        self.assertEqual(pref["__opt_hold_parent"], "u.s[0].f")
        self.assertEqual(pref["__opt_is_hold_parent"], "u.s[0].f")

        p_pk, d_pk, _ = _run_sv_json(r25.SV_S1_PACKED)
        self.assertEqual(p_pk.returncode, 0, p_pk.stderr)
        ep_pk = r25._ep_delays(d_pk)
        self.assertAlmostEqual(ep_pk["top.s[0].f[4:0]"], 7.7, places=4)
        self.assertAlmostEqual(ep_pk["top.s[3].f[7:3]"], 7.7, places=4)
        self.assertAlmostEqual(ep_pk["top.s[0].f"], 11.1, places=4)
        self.assertAlmostEqual(ep_pk["top.s[3].f"], 11.1, places=4)
        self.assertAlmostEqual(ep_pk["top.z0"], 61.6, places=4)
        self.assertAlmostEqual(ep_pk["top.z1"], 61.6, places=4)
        self.assertAlmostEqual(ep_pk["top.y"], 76.1, places=4)

        p_hu, d_hu, _ = _run_sv_json(r25.SV_H_STRUCT_UD)
        self.assertEqual(p_hu.returncode, 0, p_hu.stderr)
        ep_hu = r25._ep_delays(d_hu)
        self.assertAlmostEqual(ep_hu["top.s[0].f[4:0]"], 7.7, places=4)
        self.assertAlmostEqual(ep_hu["top.s[3].f[7:3]"], 7.7, places=4)
        self.assertAlmostEqual(ep_hu["top.z0_q_dpin"], 61.6, places=4)
        self.assertAlmostEqual(ep_hu["top.z1_q_dpin"], 61.6, places=4)
        self.assertAlmostEqual(ep_hu["top.y0_q_dpin"], 76.1, places=4)

        p_ns, d_ns, _ = _run_sv_json(r25.SV_S1_NOSTRUCT)
        self.assertEqual(p_ns.returncode, 0, p_ns.stderr)
        ep_ns = r25._ep_delays(d_ns)
        self.assertAlmostEqual(ep_ns["top.s[0][4:0]"], 7.7, places=4)
        self.assertAlmostEqual(ep_ns["top.s[3][7:3]"], 7.7, places=4)
        self.assertAlmostEqual(ep_ns["top.z0"], 61.6, places=4)
        self.assertAlmostEqual(ep_ns["top.z1"], 61.6, places=4)
        self.assertAlmostEqual(ep_ns["top.y"], 76.1, places=4)

        p_k1, d_k1, _ = _run_sv_json(r23.SV_K_ONE)
        self.assertEqual(p_k1.returncode, 0, p_k1.stderr)
        ep_k1 = r25._ep_delays(d_k1)
        self.assertAlmostEqual(ep_k1["top.y"], 25.0, places=4)
        self.assertAlmostEqual(ep_k1["top.m[0]"], 19.3, places=4)
        self.assertAlmostEqual(ep_k1["top.m[0][0+:4]"], 5.7, places=4)

        for sv in (r25.SV_S1_PACKED, r23.SV_K_ONE):
            _, d0, _ = _run_sv_json(sv, env_extra={"LDE_O1_MEMO": "0"})
            _, d1, _ = _run_sv_json(sv, env_extra={"LDE_O1_MEMO": "1"})
            pm, dm, _ = _run_sv_json(sv, env_extra={"LDE_W27_AGREE": "1", "LDE_M3_SHADOW": "1"})
            self.assertEqual(pm.returncode, 0, pm.stderr)
            self.assertEqual(r25._ep_delays(d0), r25._ep_delays(d1))
            self.assertEqual(r25._ep_delays(d1), r25._ep_delays(dm))
            self.assertNotIn("sound=NO", pm.stdout + pm.stderr)

    def test_04_keep84_dyn_elem_fixed_bit_write(self):
        p, d, _ = _run_sv_json(SV_K84)
        self.assertEqual(p.returncode, 0, p.stderr)
        eps = r25._ep_delays(d)
        self.assertGreaterEqual(eps["top.y0_q_dpin"], 19.6)
        self.assertGreaterEqual(eps["top.z0_q_dpin"], 3.3)
        self.assertAlmostEqual(eps["top.m[idx][7]"], 8.4, places=4)

        pl, dl, _ = _run_sv_json(SV_K84_LATE)
        self.assertEqual(pl.returncode, 0, pl.stderr)
        self.assertAlmostEqual(r25._ep_delays(dl)["top.m[idx][7]"], 8.3, places=4)

        ps, ds, _ = _run_sv_json(SV_K84_STATIC)
        self.assertEqual(ps.returncode, 0, ps.stderr)
        self.assertEqual(r25._ep_delays(ds), {})

        pv, dv, _ = _run_sv_json(SV_K84_VARIANTS)
        self.assertEqual(pv.returncode, 0, pv.stderr)
        epv = r25._ep_delays(dv)
        for k in ("top.m[idx][3:0]", "top.m[idx][2+:4]", "top.s[idx].f[7]",
                  "top.m3[idx][jdx][7]", "top.y0", "top.y1", "top.y2", "top.y3", "top.y4"):
            self.assertAlmostEqual(epv[k], 4.3, places=4)

        _, d0, _ = _run_sv_json(SV_K84, env_extra={"LDE_O1_MEMO": "0"})
        pm, dm, _ = _run_sv_json(SV_K84, env_extra={"LDE_W27_AGREE": "1", "LDE_M3_SHADOW": "1"})
        self.assertEqual(pm.returncode, 0, pm.stderr)
        self.assertEqual(r25._ep_delays(d0), eps)
        self.assertEqual(r25._ep_delays(dm), eps)
        self.assertNotIn("sound=NO", pm.stdout + pm.stderr)

    def test_05_cache_and_workers_parity(self):
        for sv in (SV_K82, r25.SV_S1_PACKED, SV_K84):
            (p1, d1), (p2, d2) = _run_sv_cache(sv)
            self.assertEqual(p1.returncode, 0, p1.stderr)
            self.assertEqual(p2.returncode, 0, p2.stderr)
            self.assertEqual(r25._ep_delays(d1), r25._ep_delays(d2))

            pw, dw, _ = _run_sv_json(sv, extra_args=("--workers", "2"))
            self.assertEqual(pw.returncode, 0, pw.stderr)
            self.assertEqual(r25._ep_delays(d1), r25._ep_delays(dw))


if __name__ == "__main__":
    unittest.main()
