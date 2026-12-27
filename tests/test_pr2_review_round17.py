#!/usr/bin/env python3
"""PR #2 Round 17 review regression suite (KEEP-56, KEEP-57, KEEP-58, KEEP-49 residual)."""

import json
import os
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")


def _run_lde_json(sv_files, top, extra_args=(), max_paths="100000", timeout_s=45):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r17_") as td:
        out_j = os.path.join(td, "out.json")
        cmd = [
            sys.executable, "-B", os.path.join(SRC, "lde.py"),
            "--top", top, "--no-report", "--max-paths", str(max_paths),
            "--format", "json", "-o", out_j,
        ]
        cmd.extend(extra_args)
        cmd.extend(sv_files)
        env = os.environ.copy()
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        proc = subprocess.run(
            cmd, cwd=ROOT, env=env, capture_output=True, text=True, timeout=timeout_s
        )
        data = None
        if os.path.isfile(out_j):
            with open(out_j, "r", encoding="utf-8") as fh:
                data = json.load(fh)
        return proc, data


def _ep_delays(data):
    out = {}
    for p in (data or {}).get("paths") or []:
        ep = p.get("endpoint")
        val = p.get("comb_fo4")
        if ep is None or val is None:
            continue
        if ep not in out or val > out[ep]:
            out[ep] = val
    return out


def _write_file(path, text):
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(text)


class TestPR2ReviewRound17(unittest.TestCase):
    def test_01_keep56_pkg_localparam_collision(self):
        with tempfile.TemporaryDirectory(prefix="lde_r17_k56_") as td:
            # Base repro: same-named localparam DW initialised from distinct package params.
            sv_base = os.path.join(td, "k56_base.sv")
            _write_file(
                sv_base,
                "package p; parameter int A = 4; parameter int B = 32; endpackage\n"
                "module c0(input logic [31:0] a, b, output logic [31:0] q);\n"
                "  localparam int DW = p::A;\n"
                "  assign q = a[DW-1:0] + b[DW-1:0];\n"
                "endmodule\n"
                "module c1(input logic [31:0] a, b, output logic [31:0] q);\n"
                "  localparam int DW = p::B;\n"
                "  assign q = a[DW-1:0] * b[DW-1:0];\n"
                "endmodule\n"
                "module top(input logic [31:0] ia, ib, output logic [31:0] y0, y1);\n"
                "  c0 u0(.a(ia), .b(ib), .q(y0));\n"
                "  c1 u1(.a(ia), .b(ib), .q(y1));\n"
                "endmodule\n",
            )
            p, d = _run_lde_json([sv_base], "top")
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            eps = _ep_delays(d)
            self.assertAlmostEqual(eps["top.y0"], 4.0, places=2)
            self.assertAlmostEqual(eps["top.y1"], 20.0, places=2)

            # Reversed module declaration order must match.
            sv_rev = os.path.join(td, "k56_rev.sv")
            _write_file(
                sv_rev,
                "package p; parameter int A = 4; parameter int B = 32; endpackage\n"
                "module c1(input logic [31:0] a, b, output logic [31:0] q);\n"
                "  localparam int DW = p::B;\n"
                "  assign q = a[DW-1:0] * b[DW-1:0];\n"
                "endmodule\n"
                "module c0(input logic [31:0] a, b, output logic [31:0] q);\n"
                "  localparam int DW = p::A;\n"
                "  assign q = a[DW-1:0] + b[DW-1:0];\n"
                "endmodule\n"
                "module top(input logic [31:0] ia, ib, output logic [31:0] y0, y1);\n"
                "  c0 u0(.a(ia), .b(ib), .q(y0));\n"
                "  c1 u1(.a(ia), .b(ib), .q(y1));\n"
                "endmodule\n",
            )
            pr, dr = _run_lde_json([sv_rev], "top")
            self.assertEqual(pr.returncode, 0, pr.stdout + pr.stderr)
            eps_r = _ep_delays(dr)
            self.assertAlmostEqual(eps_r["top.y0"], 4.0, places=2)
            self.assertAlmostEqual(eps_r["top.y1"], 20.0, places=2)

            # Literal localparam collision across modules.
            sv_lit = os.path.join(td, "k56_lit.sv")
            _write_file(
                sv_lit,
                "module c0(input logic [31:0] a, b, output logic [31:0] q);\n"
                "  localparam int DW = 4;\n"
                "  assign q = a[DW-1:0] + b[DW-1:0];\n"
                "endmodule\n"
                "module c1(input logic [31:0] a, b, output logic [31:0] q);\n"
                "  localparam int DW = 32;\n"
                "  assign q = a[DW-1:0] * b[DW-1:0];\n"
                "endmodule\n"
                "module top(input logic [31:0] ia, ib, output logic [31:0] y0, y1);\n"
                "  c0 u0(.a(ia), .b(ib), .q(y0));\n"
                "  c1 u1(.a(ia), .b(ib), .q(y1));\n"
                "endmodule\n",
            )
            pl, dl = _run_lde_json([sv_lit], "top")
            self.assertEqual(pl.returncode, 0, pl.stdout + pl.stderr)
            eps_l = _ep_delays(dl)
            self.assertAlmostEqual(eps_l["top.y0"], 4.0, places=2)
            self.assertAlmostEqual(eps_l["top.y1"], 20.0, places=2)

            # Indexed part-select [0+:DW], <, ==, ^, >>, function actual, arithmetic init, struct member.
            sv_ops = os.path.join(td, "k56_ops.sv")
            _write_file(
                sv_ops,
                "package p; parameter int A = 4; parameter int B = 32; endpackage\n"
                "typedef struct packed { logic [31:0] f; } st_t;\n"
                "module c0(input logic [31:0] a, b, input logic [4:0] sh, input st_t sa, sb,\n"
                "          output logic [31:0] q0, q1, q2, q3, q4, q5, q6);\n"
                "  localparam int DW = p::A;\n"
                "  function automatic logic [31:0] red(input logic [31:0] x); return ^x; endfunction\n"
                "  assign q0 = a[0+:DW] * b[0+:DW];\n"
                "  assign q1 = (a[DW-1:0] < b[DW-1:0]);\n"
                "  assign q2 = (a[DW-1:0] == b[DW-1:0]);\n"
                "  assign q3 = ^a[DW-1:0];\n"
                "  assign q4 = a[DW-1:0] >> sh;\n"
                "  assign q5 = red(a[DW-1:0]);\n"
                "  assign q6 = sa.f[DW-1:0] * sb.f[DW-1:0];\n"
                "endmodule\n"
                "module c1(input logic [31:0] a, b, input logic [4:0] sh, input st_t sa, sb,\n"
                "          output logic [31:0] q0, q1, q2, q3, q4, q5, q6);\n"
                "  localparam int DW = p::B;\n"
                "  function automatic logic [31:0] red(input logic [31:0] x); return ^x; endfunction\n"
                "  assign q0 = a[0+:DW] * b[0+:DW];\n"
                "  assign q1 = (a[DW-1:0] < b[DW-1:0]);\n"
                "  assign q2 = (a[DW-1:0] == b[DW-1:0]);\n"
                "  assign q3 = ^a[DW-1:0];\n"
                "  assign q4 = a[DW-1:0] >> sh;\n"
                "  assign q5 = red(a[DW-1:0]);\n"
                "  assign q6 = sa.f[DW-1:0] * sb.f[DW-1:0];\n"
                "endmodule\n"
                "module top(input logic [31:0] ia, ib, input logic [4:0] sh, input st_t sa, sb,\n"
                "           output logic [31:0] a0, a1, a2, a3, a4, a5, a6,\n"
                "                               b0, b1, b2, b3, b4, b5, b6);\n"
                "  c0 u0(ia, ib, sh, sa, sb, a0, a1, a2, a3, a4, a5, a6);\n"
                "  c1 u1(ia, ib, sh, sa, sb, b0, b1, b2, b3, b4, b5, b6);\n"
                "endmodule\n",
            )
            po, do = _run_lde_json([sv_ops], "top")
            self.assertEqual(po.returncode, 0, po.stdout + po.stderr)
            eps_o = _ep_delays(do)
            self.assertAlmostEqual(eps_o["top.a0"], 8.0, places=2)
            self.assertAlmostEqual(eps_o["top.b0"], 20.0, places=2)
            self.assertAlmostEqual(eps_o["top.a1"], 4.0, places=2)
            self.assertAlmostEqual(eps_o["top.b1"], 10.0, places=2)
            self.assertAlmostEqual(eps_o["top.a2"], 3.6, places=2)
            self.assertAlmostEqual(eps_o["top.b2"], 7.5, places=2)
            self.assertAlmostEqual(eps_o["top.a3"], 3.0, places=2)
            self.assertAlmostEqual(eps_o["top.b3"], 7.5, places=2)
            self.assertAlmostEqual(eps_o["top.a4"], 4.4, places=2)
            self.assertAlmostEqual(eps_o["top.b4"], 8.5, places=2)
            self.assertAlmostEqual(eps_o["top.a5"], 3.0, places=2)
            self.assertAlmostEqual(eps_o["top.b5"], 7.5, places=2)
            self.assertAlmostEqual(eps_o["top.a6"], 8.0, places=2)
            self.assertAlmostEqual(eps_o["top.b6"], 20.0, places=2)

            # Arithmetic initialisers p::A + 0 / p::A * 8 and single-instance overridden param.
            sv_arith = os.path.join(td, "k56_arith.sv")
            _write_file(
                sv_arith,
                "package p; parameter int A = 4; endpackage\n"
                "module c0(input logic [31:0] a, b, output logic [31:0] q);\n"
                "  localparam int DW = p::A + 0;\n"
                "  assign q = a[DW-1:0] * b[DW-1:0];\n"
                "endmodule\n"
                "module c1(input logic [31:0] a, b, output logic [31:0] q);\n"
                "  localparam int DW = p::A * 8;\n"
                "  assign q = a[DW-1:0] * b[DW-1:0];\n"
                "endmodule\n"
                "module ov #(parameter int Z = 4)(input logic [31:0] a, b, output logic [31:0] q);\n"
                "  localparam int DW = Z;\n"
                "  assign q = a[0+:DW] * b[0+:DW];\n"
                "endmodule\n"
                "module top(input logic [31:0] ia, ib, output logic [31:0] y0, y1, y2);\n"
                "  c0 u0(ia, ib, y0);\n"
                "  c1 u1(ia, ib, y1);\n"
                "  ov #(.Z(32)) u2(ia, ib, y2);\n"
                "endmodule\n",
            )
            pa, da = _run_lde_json([sv_arith], "top")
            self.assertEqual(pa.returncode, 0, pa.stdout + pa.stderr)
            eps_a = _ep_delays(da)
            self.assertAlmostEqual(eps_a["top.y0"], 8.0, places=2)
            self.assertAlmostEqual(eps_a["top.y1"], 20.0, places=2)
            self.assertAlmostEqual(eps_a["top.y2"], 20.0, places=2)

    def test_02_keep57_sibling_block_widths_and_bits(self):
        with tempfile.TemporaryDirectory(prefix="lde_r17_k57_") as td:
            # (a) Sibling always_comb blocks declaring same-named x, z with distinct widths.
            for label, k0, k1 in (("32_24", 32, 24), ("24_32", 24, 32)):
                sv_a = os.path.join(td, f"k57a_{label}.sv")
                _write_file(
                    sv_a,
                    "module top(input logic [31:0] ia, ib, output logic [31:0] y0, y1);\n"
                    f"  always_comb begin localparam int K = {k0}; logic [K-1:0] x, z; x = ia; z = ib; y0 = x * z; end\n"
                    f"  always_comb begin localparam int K = {k1}; logic [K-1:0] x, z; x = ia; z = ib; y1 = x * z; end\n"
                    "endmodule\n",
                )
                p, d = _run_lde_json([sv_a], "top")
                self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
                eps = _ep_delays(d)
                self.assertAlmostEqual(eps["top.y0"], 20.0, places=2)
                self.assertAlmostEqual(eps["top.y1"], 20.0, places=2)

            # (b) Sibling generate blocks with same-named typedef word_t.
            sv_b = os.path.join(td, "k57b.sv")
            _write_file(
                sv_b,
                "module top(input logic [31:0] ia, ib, output logic y0, y1);\n"
                "  if (1) begin : g0\n"
                "    localparam int K = 32;\n"
                "    typedef logic [K-1:0] word_t;\n"
                "    always_comb begin word_t t0; t0 = ia + ib; y0 = ^t0; end\n"
                "  end\n"
                "  if (1) begin : g1\n"
                "    localparam int K = 16;\n"
                "    typedef logic [K-1:0] word_t;\n"
                "    always_comb begin word_t t1; t1 = ia + ib; y1 = ^t1; end\n"
                "  end\n"
                "endmodule\n",
            )
            pb, db = _run_lde_json([sv_b], "top")
            self.assertEqual(pb.returncode, 0, pb.stdout + pb.stderr)
            eps_b = _ep_delays(db)
            self.assertAlmostEqual(eps_b["top.y0"], 17.5, places=2)
            self.assertAlmostEqual(eps_b["top.y1"], 16.0, places=2)

            # Same-named var t with block-local typedef word_t -> conservative max width.
            sv_bs = os.path.join(td, "k57b_same.sv")
            _write_file(
                sv_bs,
                "module top(input logic [31:0] ia, ib, output logic y0, y1);\n"
                "  if (1) begin : g0\n"
                "    localparam int K = 32;\n"
                "    typedef logic [K-1:0] word_t;\n"
                "    always_comb begin word_t t; t = ia + ib; y0 = ^t; end\n"
                "  end\n"
                "  if (1) begin : g1\n"
                "    localparam int K = 16;\n"
                "    typedef logic [K-1:0] word_t;\n"
                "    always_comb begin word_t t; t = ia + ib; y1 = ^t; end\n"
                "  end\n"
                "endmodule\n",
            )
            pbs, dbs = _run_lde_json([sv_bs], "top")
            self.assertEqual(pbs.returncode, 0, pbs.stdout + pbs.stderr)
            eps_bs = _ep_delays(dbs)
            self.assertAlmostEqual(eps_bs["top.y0"], 17.5, places=2)
            self.assertAlmostEqual(eps_bs["top.y1"], 17.5, places=2)

            # (c) Block-local localparam K = $bits(tt) and $bits(logic [W-1:0]).
            sv_c = os.path.join(td, "k57c.sv")
            _write_file(
                sv_c,
                "module top(input logic [31:0] ia, ib, output logic y0, y1, y2, y3);\n"
                "  always_comb begin\n"
                "    typedef logic [15:0] tt;\n"
                "    localparam int K = $bits(tt);\n"
                "    logic [K-1:0] t0;\n"
                "    t0 = ia[K-1:0] ^ ib[K-1:0]; y0 = ^t0;\n"
                "  end\n"
                "  always_comb begin\n"
                "    typedef logic [7:0] tt;\n"
                "    localparam int K = $bits(tt);\n"
                "    logic [K-1:0] t1;\n"
                "    t1 = ia[K-1:0] ^ ib[K-1:0]; y1 = ^t1;\n"
                "  end\n"
                "  always_comb begin\n"
                "    localparam int K = $bits(logic [15:0]);\n"
                "    logic [K-1:0] t2;\n"
                "    t2 = ia[K-1:0] ^ ib[K-1:0]; y2 = ^t2;\n"
                "  end\n"
                "  always_comb begin\n"
                "    localparam int K = $bits(logic [7:0]);\n"
                "    logic [K-1:0] t3;\n"
                "    t3 = ia[K-1:0] ^ ib[K-1:0]; y3 = ^t3;\n"
                "  end\n"
                "endmodule\n",
            )
            pc, dc = _run_lde_json([sv_c], "top")
            self.assertEqual(pc.returncode, 0, pc.stdout + pc.stderr)
            eps_c = _ep_delays(dc)
            self.assertAlmostEqual(eps_c["top.y0"], 7.6, places=2)
            self.assertAlmostEqual(eps_c["top.y1"], 6.1, places=2)
            self.assertAlmostEqual(eps_c["top.y2"], 7.6, places=2)
            self.assertAlmostEqual(eps_c["top.y3"], 6.1, places=2)

            # Bonus NOTE-120: LoopGenerate locals sized by iteration-varying localparam K.
            sv_n120 = os.path.join(td, "note120.sv")
            _write_file(
                sv_n120,
                "module top(input logic [31:0] ia, ib, output logic [31:0] y0, y1);\n"
                "  logic [31:0] res [0:1];\n"
                "  for (genvar i = 0; i < 2; i++) begin : g\n"
                "    localparam int K = (i + 1) * 16;\n"
                "    logic [K-1:0] x, z;\n"
                "    assign x = ia[K-1:0];\n"
                "    assign z = ib[K-1:0];\n"
                "    assign res[i] = x * z;\n"
                "  end\n"
                "  assign y0 = res[0];\n"
                "  assign y1 = res[1];\n"
                "endmodule\n",
            )
            pn, dn = _run_lde_json([sv_n120], "top")
            self.assertEqual(pn.returncode, 0, pn.stdout + pn.stderr)
            eps_n = _ep_delays(dn)
            self.assertAlmostEqual(eps_n["top.y0"], 16.0, places=2)
            self.assertAlmostEqual(eps_n["top.y1"], 20.0, places=2)

            # GenerateBlock chained localparam K -> typedef [K-1:0] tt -> localparam M = $bits(tt).
            sv_gb_bits = os.path.join(td, "gb_bits_chain.sv")
            _write_file(
                sv_gb_bits,
                "module top(input logic [31:0] ia, ib, output logic y0, y1);\n"
                "  if (1) begin : g0\n"
                "    localparam int K = 16;\n"
                "    typedef logic [K-1:0] tt;\n"
                "    localparam int M = $bits(tt);\n"
                "    logic [M-1:0] t0;\n"
                "    assign t0 = ia[M-1:0] ^ ib[M-1:0];\n"
                "    assign y0 = ^t0;\n"
                "  end\n"
                "  if (1) begin : g1\n"
                "    localparam int K = 8;\n"
                "    typedef logic [K-1:0] tt;\n"
                "    localparam int M = $bits(tt);\n"
                "    logic [M-1:0] t1;\n"
                "    assign t1 = ia[M-1:0] ^ ib[M-1:0];\n"
                "    assign y1 = ^t1;\n"
                "  end\n"
                "endmodule\n",
            )
            pgb, dgb = _run_lde_json([sv_gb_bits], "top")
            self.assertEqual(pgb.returncode, 0, pgb.stdout + pgb.stderr)
            eps_gb = _ep_delays(dgb)
            self.assertAlmostEqual(eps_gb["top.y0"], 7.6, places=2)
            self.assertAlmostEqual(eps_gb["top.y1"], 6.1, places=2)

            # Incompatible shapes (packed vs unpacked) must still poison _R3_DECL to "__CONFLICT__".
            if SRC not in sys.path:
                sys.path.insert(0, SRC)
            import pyslang.syntax as ps
            import ast_extract
            import fo4_state
            fo4_state.reset_global_state()
            sv_inc = (
                "module m_inc;\n"
                "  always_comb begin logic [15:0] x; end\n"
                "  always_comb begin logic [7:0] x [2]; end\n"
                "endmodule\n"
            )
            tree = json.loads(ps.SyntaxTree.fromText(sv_inc).root.to_json())
            mod_j = (
                tree if tree.get("kind") == "ModuleDeclaration"
                else next(m for m in tree["members"] if m.get("kind") == "ModuleDeclaration")
            )
            ast_extract.extract_decl_widths(mod_j, "m_inc", {})
            self.assertEqual(fo4_state._R3_DECL["m_inc"]["x"], "__CONFLICT__")

    def test_03_keep58_nested_index_brackets(self):
        with tempfile.TemporaryDirectory(prefix="lde_r17_k58_") as td:
            cases = [
                ("packed",
                 "module top(input logic [31:0] ia, input logic [2:0] s, input logic [3:0][31:0] m, output logic [31:0] y); assign y = m[s[0]] * ia; endmodule",
                 "module top(input logic [31:0] ia, input logic [2:0] s, input logic [3:0][31:0] m, output logic [31:0] y); logic [31:0] u; assign u = m[s[0]]; assign y = u * ia; endmodule",
                 23.4),
                ("unpacked",
                 "module top(input logic [31:0] ia, input logic [2:0] s, input logic [31:0] mem [0:3], output logic [31:0] y); assign y = mem[s[0]] * ia; endmodule",
                 "module top(input logic [31:0] ia, input logic [2:0] s, input logic [31:0] mem [0:3], output logic [31:0] y); logic [31:0] u; assign u = mem[s[0]]; assign y = u * ia; endmodule",
                 21.7),
                ("shift",
                 "module top(input logic [31:0] ia, input logic [2:0] s, input logic [3:0][31:0] m, output logic [31:0] y); assign y = m[s[0]] >> ia[4:0]; endmodule",
                 "module top(input logic [31:0] ia, input logic [2:0] s, input logic [3:0][31:0] m, output logic [31:0] y); logic [31:0] u; assign u = m[s[0]]; assign y = u >> ia[4:0]; endmodule",
                 11.9),
                ("slice_idx",
                 "module top(input logic [31:0] ia, input logic [2:0] s, input logic [3:0][31:0] m, output logic [31:0] y); assign y = m[s[1:0]] * ia; endmodule",
                 "module top(input logic [31:0] ia, input logic [2:0] s, input logic [3:0][31:0] m, output logic [31:0] y); logic [31:0] u; assign u = m[s[1:0]]; assign y = u * ia; endmodule",
                 23.4),
                ("brace_idx",
                 "module top(input logic [31:0] ia, input logic [2:0] s, input logic [3:0][31:0] m, output logic [31:0] y); assign y = m[{1'b0, s[0]}] * ia; endmodule",
                 "module top(input logic [31:0] ia, input logic [2:0] s, input logic [3:0][31:0] m, output logic [31:0] y); logic [31:0] u; assign u = m[{1'b0, s[0]}]; assign y = u * ia; endmodule",
                 23.4),
                ("arr3d",
                 "module top(input logic [31:0] ia, input logic [2:0] s, t, input logic [1:0][3:0][31:0] m3, output logic [31:0] y); assign y = m3[s[0]][t[0]] * ia; endmodule",
                 "module top(input logic [31:0] ia, input logic [2:0] s, t, input logic [1:0][3:0][31:0] m3, output logic [31:0] y); logic [31:0] u; assign u = m3[s[0]][t[0]]; assign y = u * ia; endmodule",
                 21.7),
                ("struct_arr",
                 "typedef struct packed { logic [31:0] f; logic g; } st_t; module top(input logic [31:0] ia, input logic [2:0] s, input st_t [3:0] arr, output logic [31:0] y); assign y = arr[s[0]].f * ia; endmodule",
                 "typedef struct packed { logic [31:0] f; logic g; } st_t; module top(input logic [31:0] ia, input logic [2:0] s, input st_t [3:0] arr, output logic [31:0] y); logic [31:0] u; assign u = arr[s[0]].f; assign y = u * ia; endmodule",
                 23.4),
            ]
            for name, sv_txt, ctrl_txt, expected in cases:
                sv_f = os.path.join(td, f"{name}.sv")
                ctrl_f = os.path.join(td, f"{name}_ctrl.sv")
                _write_file(sv_f, sv_txt + "\n")
                _write_file(ctrl_f, ctrl_txt + "\n")
                p1, d1 = _run_lde_json([sv_f], "top")
                p2, d2 = _run_lde_json([ctrl_f], "top")
                self.assertEqual(p1.returncode, 0, f"{name}: {p1.stdout}{p1.stderr}")
                self.assertEqual(p2.returncode, 0, f"{name} ctrl: {p2.stdout}{p2.stderr}")
                v1 = _ep_delays(d1)["top.y"]
                v2 = _ep_delays(d2)["top.y"]
                self.assertAlmostEqual(v1, expected, places=2, msg=name)
                self.assertAlmostEqual(v1, v2, places=2, msg=name)

            # Negative control: true 1-bit element select m[s[0]][0] remains 1-bit.
            sv_bit = os.path.join(td, "bit1.sv")
            _write_file(
                sv_bit,
                "module top(input logic [31:0] ia, input logic [2:0] s, input logic [3:0][31:0] m, output logic [31:0] y);\n"
                "  assign y = m[s[0]][0] * ia;\n"
                "endmodule\n",
            )
            pb, db = _run_lde_json([sv_bit], "top")
            self.assertEqual(pb.returncode, 0, pb.stdout + pb.stderr)
            self.assertAlmostEqual(_ep_delays(db)["top.y"], 4.4, places=2)

    def test_04_keep49_residual_while_forms(self):
        with tempfile.TemporaryDirectory(prefix="lde_r17_k49_") as td:
            # Form (i): target read in loop condition.
            sv_i = os.path.join(td, "k49_i.sv")
            _write_file(
                sv_i,
                "module top(input logic clk, input logic [127:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [127:0] m; assign m = a * b;\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0; while (i < 8 && !c[7]) begin c = c * m[i*8+:8]; i = i + 1; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            pi, di = _run_lde_json([sv_i], "top")
            self.assertEqual(pi.returncode, 0, pi.stdout + pi.stderr)
            yi = _ep_delays(di)["top.y"]
            self.assertGreaterEqual(yi, 57.3)
            self.assertLessEqual(yi, 124.0)
            out_i = pi.stdout + pi.stderr
            self.assertIn("using conservative 2-iteration walk", out_i)
            self.assertNotIn("walking body once", out_i)

            # Form (i) variant: runtime c != 0 condition with shift update.
            sv_ic = os.path.join(td, "k49_ic.sv")
            _write_file(
                sv_ic,
                "module top(input logic clk, input logic [7:0] d, output logic [7:0] y);\n"
                "  logic [7:0] c;\n"
                "  always_comb begin\n"
                "    c = d; while (c != 0) begin c = c >> 1; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            pic, dic = _run_lde_json([sv_ic], "top")
            self.assertEqual(pic.returncode, 0, pic.stdout + pic.stderr)
            self.assertIn("top.y", _ep_delays(dic))

            # Sole-target guard: const-seeded c written only by step stays in 2-iter fallback.
            sv_sole = os.path.join(td, "k49_sole.sv")
            _write_file(
                sv_sole,
                "module top(input logic [7:0] e, output logic [7:0] y);\n"
                "  logic [7:0] c;\n"
                "  always_comb begin\n"
                "    c = 8'd1; while (c < e) c = c * 2;\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            psole, dsole = _run_lde_json([sv_sole], "top")
            self.assertEqual(psole.returncode, 0, psole.stdout + psole.stderr)
            self.assertAlmostEqual(_ep_delays(dsole)["top.y"], 9.4, places=2)

            # Form (ii) static: while (1) begin if (i >= 8) break; ... end == exact 124.0.
            sv_ii = os.path.join(td, "k49_ii.sv")
            _write_file(
                sv_ii,
                "module top(input logic clk, input logic [127:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [127:0] m; assign m = a * b;\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0; while (1) begin if (i >= 8) break; c = c * m[i*8+:8]; i = i + 1; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            pii, dii = _run_lde_json([sv_ii], "top")
            self.assertEqual(pii.returncode, 0, pii.stdout + pii.stderr)
            self.assertAlmostEqual(_ep_delays(dii)["top.y"], 124.0, places=2)

            # Form (ii) unresolved: while (1) with runtime break bound.
            sv_iiu = os.path.join(td, "k49_iiu.sv")
            _write_file(
                sv_iiu,
                "module top(input logic clk, input logic [127:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [127:0] m; assign m = a * b;\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0; while (1) begin if (i >= e[2:0]) break; c = c * m[i*8+:8]; i = i + 1; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            piiu, diiu = _run_lde_json([sv_iiu], "top")
            self.assertEqual(piiu.returncode, 0, piiu.stdout + piiu.stderr)
            self.assertGreaterEqual(_ep_delays(diiu)["top.y"], 57.3)

            # Form (iii): unresolved outer while around resolved inner while.
            sv_iii = os.path.join(td, "k49_iii.sv")
            _write_file(
                sv_iii,
                "module top(input logic clk, input logic [127:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [127:0] m; assign m = a * b;\n"
                "  logic [7:0] c; int i, j;\n"
                "  always_comb begin\n"
                "    c = d; j = 0;\n"
                "    while (j < e[1:0]) begin\n"
                "      i = 0; while (i < 2) begin c = c * m[(j*2+i)*8+:8]; i = i + 1; end\n"
                "      j = j + 1;\n"
                "    end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            piii, diii = _run_lde_json([sv_iii], "top")
            self.assertEqual(piii.returncode, 0, piii.stdout + piii.stderr)
            yiii = _ep_delays(diii)["top.y"]
            self.assertGreaterEqual(yiii, 87.3)
            self.assertLessEqual(yiii, 100.0)

            # Form (iv): unresolved while in else arm matches if arm.
            sv_else = os.path.join(td, "k49_else.sv")
            _write_file(
                sv_else,
                "module top(input logic clk, input logic [127:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [127:0] m; assign m = a * b;\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0;\n"
                "    if (e[0]) c = e;\n"
                "    else begin while (i < e[2:0]) begin c = c * m[i*8+:8]; i = i + 1; end end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            sv_if = os.path.join(td, "k49_if.sv")
            _write_file(
                sv_if,
                "module top(input logic clk, input logic [127:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [127:0] m; assign m = a * b;\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0;\n"
                "    if (e[0]) begin while (i < e[2:0]) begin c = c * m[i*8+:8]; i = i + 1; end end\n"
                "    else c = e;\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            pe, de = _run_lde_json([sv_else], "top")
            pf, df = _run_lde_json([sv_if], "top")
            self.assertEqual(pe.returncode, 0, pe.stdout + pe.stderr)
            self.assertEqual(pf.returncode, 0, pf.stdout + pf.stderr)
            self.assertAlmostEqual(_ep_delays(de)["top.y"], 69.0, places=2)
            self.assertAlmostEqual(_ep_delays(de)["top.y"], _ep_delays(df)["top.y"], places=2)

            # Unresolved repeat uses 2-iteration conservative fallback and accurate warning.
            sv_rep = os.path.join(td, "k49_rep.sv")
            _write_file(
                sv_rep,
                "module top(input logic clk, input logic [127:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [127:0] m; assign m = a * b;\n"
                "  logic [7:0] c;\n"
                "  always_comb begin\n"
                "    c = d; repeat (e[1:0]) begin c = c * m[7:0]; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            pr, dr = _run_lde_json([sv_rep], "top")
            self.assertEqual(pr.returncode, 0, pr.stdout + pr.stderr)
            self.assertGreaterEqual(_ep_delays(dr)["top.y"], 55.4)
            out_r = pr.stdout + pr.stderr
            self.assertIn("using conservative 2-iteration walk", out_r)
            self.assertNotIn("walking body once", out_r)

    def test_05_determinism_and_cache_parity(self):
        with tempfile.TemporaryDirectory(prefix="lde_r17_det_") as td:
            pkg_sv = os.path.join(td, "pkg.sv")
            rtl_sv = os.path.join(td, "rtl.sv")
            cache_f = os.path.join(td, "lde.cache")
            _write_file(pkg_sv, "package p; parameter int A = 4; parameter int B = 32; endpackage\n")
            _write_file(
                rtl_sv,
                "module c0(input logic [31:0] a, b, output logic [31:0] q);\n"
                "  localparam int DW = p::A;\n"
                "  assign q = a[DW-1:0] + b[DW-1:0];\n"
                "endmodule\n"
                "module c1(input logic [31:0] a, b, output logic [31:0] q);\n"
                "  localparam int DW = p::B;\n"
                "  assign q = a[DW-1:0] * b[DW-1:0];\n"
                "endmodule\n"
                "module top(input logic [31:0] ia, ib, input logic [2:0] s, input logic [3:0][31:0] m,\n"
                "           output logic [31:0] y0, y1, y2, y3, y4);\n"
                "  c0 u0(ia, ib, y0);\n"
                "  c1 u1(ia, ib, y1);\n"
                "  always_comb begin localparam int K = 32; logic [K-1:0] x, z; x = ia; z = ib; y2 = x * z; end\n"
                "  always_comb begin localparam int K = 24; logic [K-1:0] x, z; x = ia; z = ib; y3 = x * z; end\n"
                "  assign y4 = m[s[0]] * ia;\n"
                "endmodule\n",
            )
            p1, d1 = _run_lde_json([pkg_sv, rtl_sv], "top", ("--workers", "1", "--cache", cache_f))
            p2, d2 = _run_lde_json([pkg_sv, rtl_sv], "top", ("--workers", "2", "--cache", cache_f))
            self.assertEqual(p1.returncode, 0, p1.stdout + p1.stderr)
            self.assertEqual(p2.returncode, 0, p2.stdout + p2.stderr)
            self.assertEqual(
                json.dumps(d1["paths"], sort_keys=True),
                json.dumps(d2["paths"], sort_keys=True),
            )
            # Package value edit must invalidate cache cleanly.
            _write_file(pkg_sv, "package p; parameter int A = 4; parameter int B = 8; endpackage\n")
            pw, dw = _run_lde_json([pkg_sv, rtl_sv], "top", ("--cache", cache_f))
            pn, dn = _run_lde_json([pkg_sv, rtl_sv], "top", ("--no-cache",))
            self.assertEqual(pw.returncode, 0, pw.stdout + pw.stderr)
            self.assertEqual(pn.returncode, 0, pn.stdout + pn.stderr)
            self.assertAlmostEqual(_ep_delays(dw)["top.y1"], 12.0, places=2)
            self.assertEqual(
                json.dumps(dw["paths"], sort_keys=True),
                json.dumps(dn["paths"], sort_keys=True),
            )

    def test_06_keep_r17_1_inst_boundary_and_zero_param_child(self):
        with tempfile.TemporaryDirectory(prefix="lde_r17_k1_") as td:
            cases = [
                (
                    "zero_param_pkg",
                    "package pkg; parameter int DW = 32; endpackage\n"
                    "module child(input logic [31:0] a, b, output logic [31:0] q);\n"
                    "  import pkg::*;\n"
                    "  assign q = a[DW-1:0] * b[DW-1:0];\n"
                    "endmodule\n"
                    "module top #(parameter int DW = 4)(input logic [31:0] ia, ib, output logic [31:0] y);\n"
                    "  child u0(.a(ia), .b(ib), .q(y));\n"
                    "endmodule\n",
                    {"top.y": 20.0},
                ),
                (
                    "zero_param_pkg_vs_sibling",
                    "package pkg; parameter int DW = 16; endpackage\n"
                    "module child(input logic [31:0] a, b, output logic [31:0] q);\n"
                    "  import pkg::*;\n"
                    "  assign q = a[DW-1:0] * b[DW-1:0];\n"
                    "endmodule\n"
                    "module child2(input logic [31:0] a, b, output logic [31:0] q);\n"
                    "  localparam int DW = 32;\n"
                    "  assign q = a[DW-1:0] * b[DW-1:0];\n"
                    "endmodule\n"
                    "module top #(parameter int DW = 4)(input logic [31:0] ia, ib, output logic [31:0] y0, y1);\n"
                    "  child u0(.a(ia), .b(ib), .q(y0));\n"
                    "  child2 u1(.a(ia), .b(ib), .q(y1));\n"
                    "endmodule\n",
                    {"top.y0": 16.0, "top.y1": 20.0},
                ),
                (
                    "gen_localparam_under_top",
                    "module child(input logic [31:0] a, b, output logic [31:0] q);\n"
                    "  if (1) begin : g\n"
                    "    localparam int DW = 32;\n"
                    "    assign q = a[DW-1:0] * b[DW-1:0];\n"
                    "  end\n"
                    "endmodule\n"
                    "module top #(parameter int DW = 4)(input logic [31:0] ia, ib, output logic [31:0] y);\n"
                    "  child u0(.a(ia), .b(ib), .q(y));\n"
                    "endmodule\n",
                    {"top.y": 20.0},
                ),
            ]
            for label, sv_txt, expected in cases:
                sv_f = os.path.join(td, f"{label}.sv")
                _write_file(sv_f, sv_txt)
                p, d = _run_lde_json([sv_f], "top")
                self.assertEqual(p.returncode, 0, f"{label}: {p.stdout}{p.stderr}")
                eps = _ep_delays(d)
                for ep, exp_v in expected.items():
                    self.assertAlmostEqual(eps[ep], exp_v, places=2, msg=f"{label}:{ep}")

    def test_07_keep_r17_2_collided_const_subtree_and_invocation(self):
        with tempfile.TemporaryDirectory(prefix="lde_r17_k2_") as td:
            c0_src = (
                "module c0(input logic [31:0] a, b, output logic [31:0] q0, output logic q1);\n"
                "  localparam int DW = 4;\n"
                "  assign q0 = a[$clog2(DW)-1:0] * b[$clog2(DW)-1:0];\n"
                "  assign q1 = $onehot(DW) ? ^a[DW-1:0] : 1'b0;\n"
                "endmodule\n"
            )
            c1_src = (
                "module c1(input logic [31:0] a, b, output logic [31:0] q0, output logic q1);\n"
                "  localparam int DW = 32;\n"
                "  assign q0 = a[$clog2(DW)-1:0] * b[$clog2(DW)-1:0];\n"
                "  assign q1 = $onehot(DW) ? ^a[DW-1:0] : 1'b0;\n"
                "endmodule\n"
            )
            top_src = (
                "module top(input logic [31:0] ia, ib, output logic [31:0] a0, b0, output logic a1, b1);\n"
                "  c0 u0(ia, ib, a0, a1);\n"
                "  c1 u1(ia, ib, b0, b1);\n"
                "endmodule\n"
            )
            for label, body in (("fwd", c0_src + c1_src + top_src), ("rev", c1_src + c0_src + top_src)):
                sv_f = os.path.join(td, f"k2_{label}.sv")
                _write_file(sv_f, body)
                p, d = _run_lde_json([sv_f], "top")
                self.assertEqual(p.returncode, 0, f"{label}: {p.stdout}{p.stderr}")
                eps = _ep_delays(d)
                self.assertAlmostEqual(eps["top.a0"], 4.0, places=2, msg=label)
                self.assertAlmostEqual(eps["top.b0"], 12.0, places=2, msg=label)
                self.assertAlmostEqual(eps["top.a1"], 4.7, places=2, msg=label)
                self.assertAlmostEqual(eps["top.b1"], 9.2, places=2, msg=label)

            if SRC not in sys.path:
                sys.path.insert(0, SRC)
            import pyslang.syntax as ps
            import delay_calc
            import fo4_state
            fo4_state.reset_global_state()
            fo4_state._GLOBAL_PARAM_VALUES["DW"] = 4
            fo4_state._PARAM_COLLISION_DEFAULTED.add("DW")
            tree = json.loads(ps.SyntaxTree.fromText("module m; logic x = $clog2(DW); endmodule").root.to_json())
            mod_j = (
                tree if tree.get("kind") == "ModuleDeclaration"
                else next(m for m in tree["members"] if m.get("kind") == "ModuleDeclaration")
            )
            decl = next(m for m in mod_j["members"] if m.get("kind") == "DataDeclaration")
            inv = decl["declarators"][0]["initializer"]["expr"]
            self.assertFalse(delay_calc._node_is_const_subtree(inv, {}))

    def test_08_keep_r17_3_and_4_lexical_typedef_shadowing(self):
        with tempfile.TemporaryDirectory(prefix="lde_r17_k34_") as td:
            sv_3 = os.path.join(td, "r17_3.sv")
            _write_file(
                sv_3,
                "module top(input logic [31:0] ia, output logic y0, y1, y2);\n"
                "  typedef logic [31:0] tt;\n"
                "  if (1) begin : g\n"
                "    typedef logic [7:0] tt;\n"
                "    typedef tt only_blk_t;\n"
                "    always_comb begin\n"
                "      localparam int M = $bits(only_blk_t);\n"
                "      y0 = ^ia[M-1:0];\n"
                "    end\n"
                "    always_comb begin\n"
                "      begin\n"
                "        localparam int K = $bits(tt);\n"
                "        y1 = ^ia[K-1:0];\n"
                "      end\n"
                "    end\n"
                "  end\n"
                "  assign y2 = ^ia[$bits(tt)-1:0];\n"
                "endmodule\n",
            )
            p3, d3 = _run_lde_json([sv_3], "top")
            self.assertEqual(p3.returncode, 0, p3.stdout + p3.stderr)
            eps3 = _ep_delays(d3)
            self.assertAlmostEqual(eps3["top.y0"], 4.5, places=2)
            self.assertAlmostEqual(eps3["top.y1"], 4.5, places=2)
            self.assertAlmostEqual(eps3["top.y2"], 7.5, places=2)

            sv_4a = os.path.join(td, "r17_4a.sv")
            _write_file(
                sv_4a,
                "module top(input logic [31:0] ia, output logic [7:0] y);\n"
                "  typedef logic [31:0] tt;\n"
                "  if (1) begin : g\n"
                "    typedef logic [7:0] tt;\n"
                "    localparam int M = $bits(tt);\n"
                "    localparam int N = M;\n"
                "    for (genvar i = 0; i < N; i++) begin : gi\n"
                "      assign y[i] = ia[i] ^ ia[i+1];\n"
                "    end\n"
                "  end\n"
                "endmodule\n",
            )
            p4a, d4a = _run_lde_json([sv_4a], "top")
            self.assertEqual(p4a.returncode, 0, p4a.stdout + p4a.stderr)
            eps4a = _ep_delays(d4a)
            self.assertEqual(sorted(eps4a.keys()), [f"top.y[{i}]" for i in range(8)])
            for i in range(8):
                self.assertAlmostEqual(eps4a[f"top.y[{i}]"], 1.6, places=2)

            sv_4b = os.path.join(td, "r17_4b.sv")
            _write_file(
                sv_4b,
                "module top(input logic sel, input logic [31:0] ia, output logic y0, y1);\n"
                "  typedef logic [31:0] tt;\n"
                "  always_comb begin\n"
                "    y0 = 1'b0;\n"
                "    y1 = 1'b0;\n"
                "    case (sel)\n"
                "      1'b0: begin\n"
                "        typedef logic [7:0] tt;\n"
                "        localparam int M = $bits(tt);\n"
                "        y0 = ^ia[M-1:0];\n"
                "      end\n"
                "      default: begin\n"
                "        y1 = ^ia[$bits(tt)-1:0];\n"
                "      end\n"
                "    endcase\n"
                "  end\n"
                "endmodule\n",
            )
            p4b, d4b = _run_lde_json([sv_4b], "top")
            self.assertEqual(p4b.returncode, 0, p4b.stdout + p4b.stderr)
            eps4b = _ep_delays(d4b)
            self.assertAlmostEqual(eps4b["top.y0"], 4.5, places=2)
            self.assertAlmostEqual(eps4b["top.y1"], 7.5, places=2)

    def test_09_keep_r17_5_loopgen_shadowing_typedef(self):
        with tempfile.TemporaryDirectory(prefix="lde_r17_k5_") as td:
            sv_5 = os.path.join(td, "r17_5.sv")
            _write_file(
                sv_5,
                "module top(input logic [31:0] ia, ib, output logic [31:0] y0, y1);\n"
                "  typedef logic [7:0] word_t;\n"
                "  logic [31:0] res [0:1];\n"
                "  for (genvar i = 0; i < 2; i++) begin : g\n"
                "    localparam int K = (i + 1) * 16;\n"
                "    typedef logic [K-1:0] word_t;\n"
                "    word_t x, z;\n"
                "    assign x = ia[K-1:0];\n"
                "    assign z = ib[K-1:0];\n"
                "    assign res[i] = x * z;\n"
                "  end\n"
                "  assign y0 = res[0];\n"
                "  assign y1 = res[1];\n"
                "endmodule\n",
            )
            p5, d5 = _run_lde_json([sv_5], "top")
            self.assertEqual(p5.returncode, 0, p5.stdout + p5.stderr)
            eps5 = _ep_delays(d5)
            self.assertAlmostEqual(eps5["top.y0"], 16.0, places=2)
            self.assertAlmostEqual(eps5["top.y1"], 20.0, places=2)

    def test_10_keep_r17_6_note_a_and_note_f(self):
        with tempfile.TemporaryDirectory(prefix="lde_r17_k6_") as td:
            sv_6 = os.path.join(td, "r17_6.sv")
            _write_file(
                sv_6,
                "module top(input logic clk, input logic [127:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [127:0] m; assign m = a * b;\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0;\n"
                "    while (i < e[2:0]) begin\n"
                "      if (e[3]) break;\n"
                "      c = c * m[i*8+:8];\n"
                "      i++;\n"
                "    end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            p6, d6 = _run_lde_json([sv_6], "top")
            self.assertEqual(p6.returncode, 0, p6.stdout + p6.stderr)
            self.assertGreaterEqual(_ep_delays(d6)["top.y"], 57.3)

            sv_na = os.path.join(td, "note_a.sv")
            _write_file(
                sv_na,
                "module top(input logic clk, input logic [127:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [127:0] m; assign m = a * b;\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0;\n"
                "    while (1) begin\n"
                "      if (!(i < 8)) break;\n"
                "      c = c * m[i*8+:8];\n"
                "      i++;\n"
                "    end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            pna, dna = _run_lde_json([sv_na], "top")
            self.assertEqual(pna.returncode, 0, pna.stdout + pna.stderr)
            self.assertAlmostEqual(_ep_delays(dna)["top.y"], 124.0, places=2)

            if SRC not in sys.path:
                sys.path.insert(0, SRC)
            import pyslang.syntax as ps
            import ast_extract
            import fo4_state
            fo4_state.reset_global_state()
            sv_nf = (
                "module m_f;\n"
                "  always_comb begin typedef struct packed { logic [15:0] a; logic [15:0] b; } s_t; s_t x; end\n"
                "  always_comb begin typedef struct packed { logic [31:0] a; logic b; } s_t; s_t x; end\n"
                "endmodule\n"
            )
            tree = json.loads(ps.SyntaxTree.fromText(sv_nf).root.to_json())
            mod_j = (
                tree if tree.get("kind") == "ModuleDeclaration"
                else next(m for m in tree["members"] if m.get("kind") == "ModuleDeclaration")
            )
            ast_extract.extract_decl_widths(mod_j, "m_f", {})
            self.assertEqual(fo4_state._R3_DECL["m_f"]["x"], "__CONFLICT__")

    def test_11_keep_r17r2_1_bits_shadow_no_outer_leak(self):
        # End-to-end: outer typedef logic [31:0] tt must not leak into shadowed unpacked tt.
        with tempfile.TemporaryDirectory(prefix="lde_r17r2_") as td:
            sv_f = os.path.join(td, "r17r2_1.sv")
            _write_file(
                sv_f,
                "module top(input logic [63:0] ia, output logic [63:0] y);\n"
                "  typedef logic [31:0] tt;\n"
                "  if (1) begin : g\n"
                "    typedef logic [7:0] tt [2];\n"
                "    localparam int M = $bits(tt);\n"
                "    localparam int N = M;\n"
                "    for (genvar i = 0; i < N; i++) begin : gi\n"
                "      assign y[i] = ia[i] ^ ia[i+1];\n"
                "    end\n"
                "  end\n"
                "endmodule\n",
            )
            p, d = _run_lde_json([sv_f], "top")
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            eps = _ep_delays(d)
            self.assertNotIn("top.y[31]", eps)
            self.assertNotEqual(len(eps), 32)

            # KEEP-R17R3-1: direct $bits(tt) in loop bounds under shadowed typedef.
            for label, sv_txt, mode in (
                (
                    "gb_unpacked_with_m",
                    "module top(input logic [63:0] ia, output logic [63:0] y);\n"
                    "  typedef logic [31:0] tt;\n"
                    "  if (1) begin : g\n"
                    "    typedef logic [7:0] tt [2];\n"
                    "    localparam int M = $bits(tt);\n"
                    "    for (genvar i = 0; i < $bits(tt); i++) begin : gi\n"
                    "      assign y[i] = ia[i] ^ ia[i+1];\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                    "no32",
                ),
                (
                    "gb_unpacked_no_m",
                    "module top(input logic [63:0] ia, output logic [63:0] y);\n"
                    "  typedef logic [31:0] tt;\n"
                    "  if (1) begin : g\n"
                    "    typedef logic [7:0] tt [2];\n"
                    "    for (genvar i = 0; i < $bits(tt); i++) begin : gi\n"
                    "      assign y[i] = ia[i] ^ ia[i+1];\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                    "no32",
                ),
                (
                    "gb_packed8",
                    "module top(input logic [63:0] ia, output logic [63:0] y);\n"
                    "  typedef logic [31:0] tt;\n"
                    "  if (1) begin : g\n"
                    "    typedef logic [7:0] tt;\n"
                    "    for (genvar i = 0; i < $bits(tt); i++) begin : gi\n"
                    "      assign y[i] = ia[i] ^ ia[i+1];\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                    "exact8",
                ),
                (
                    "seq_unpacked",
                    "module top(input logic [63:0] ia, output logic [63:0] y);\n"
                    "  typedef logic [31:0] tt;\n"
                    "  always_comb begin\n"
                    "    typedef logic [7:0] tt [2];\n"
                    "    y = 64'b0;\n"
                    "    for (int i = 0; i < $bits(tt); i++) y[i] = ia[i] ^ ia[i+1];\n"
                    "  end\n"
                    "endmodule\n",
                    "no32",
                ),
                (
                    "seq_packed8",
                    "module top(input logic [63:0] ia, output logic [63:0] y);\n"
                    "  typedef logic [31:0] tt;\n"
                    "  always_comb begin\n"
                    "    typedef logic [7:0] tt;\n"
                    "    y = 64'b0;\n"
                    "    for (int i = 0; i < $bits(tt); i++) y[i] = ia[i] ^ ia[i+1];\n"
                    "  end\n"
                    "endmodule\n",
                    "exact8",
                ),
            ):
                f_k = os.path.join(td, f"{label}.sv")
                _write_file(f_k, sv_txt)
                pk, dk = _run_lde_json([f_k], "top")
                self.assertEqual(pk.returncode, 0, f"{label}: {pk.stdout}{pk.stderr}")
                eps_k = _ep_delays(dk)
                if mode == "no32":
                    self.assertNotIn("top.y[31]", eps_k, label)
                    self.assertNotEqual(len(eps_k), 32, label)
                else:
                    self.assertEqual(sorted(eps_k.keys()), [f"top.y[{i}]" for i in range(8)], label)
                    for i in range(8):
                        self.assertAlmostEqual(eps_k[f"top.y[{i}]"], 1.6, places=2, msg=label)

            # KEEP-R17R4-1: LoopGenerate must strip _lg_direct / unresolved _w31l from _eff_iter_cm.
            for label, sv_txt in (
                (
                    "lg_unres_k_direct_bits",
                    "module top #(parameter int K = 32) (input logic [63:0] ia, output logic [63:0] y);\n"
                    "  for (genvar j = 0; j < 1; j++) begin : g\n"
                    "    localparam int P = 1;\n"
                    "    typedef logic [7:0] u [2];\n"
                    "    localparam int K = $bits(u);\n"
                    "    typedef logic [K-1:0] tt;\n"
                    "    for (genvar i = 0; i < $bits(tt); i++) begin : gi\n"
                    "      assign y[i] = ia[i] ^ ia[i+1];\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                ),
                (
                    "lg_unres_k_nested_bits",
                    "module top #(parameter int K = 32) (input logic [63:0] ia, output logic [63:0] y);\n"
                    "  for (genvar j = 0; j < 1; j++) begin : g\n"
                    "    localparam int P = 1;\n"
                    "    typedef logic [7:0] u [2];\n"
                    "    localparam int K = $bits(u);\n"
                    "    typedef logic [K-1:0] tt;\n"
                    "    if (1) begin : inner\n"
                    "      localparam int M = $bits(tt);\n"
                    "      for (genvar i = 0; i < M; i++) begin : gi\n"
                    "        assign y[i] = ia[i] ^ ia[i+1];\n"
                    "      end\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                ),
            ):
                f_lg = os.path.join(td, f"{label}.sv")
                _write_file(f_lg, sv_txt)
                plg, dlg = _run_lde_json([f_lg], "top")
                self.assertEqual(plg.returncode, 0, f"{label}: {plg.stdout}{plg.stderr}")
                eps_lg = _ep_delays(dlg)
                self.assertNotIn("top.y[31]", eps_lg, label)
                self.assertNotEqual(len(eps_lg), 32, label)

            f_lgm = os.path.join(td, "lg_unres_k_mul.sv")
            _write_file(
                f_lgm,
                "module top #(parameter int K = 32) (input logic [31:0] ia, ib, output logic [31:0] y);\n"
                "  for (genvar j = 0; j < 1; j++) begin : g\n"
                "    localparam int P = 1;\n"
                "    typedef logic [7:0] u [2];\n"
                "    localparam int K = $bits(u);\n"
                "    typedef logic [K-1:0] tt;\n"
                "    tt x, z;\n"
                "    assign x = ia; assign z = ib; assign y = x * z;\n"
                "  end\n"
                "endmodule\n",
            )
            plgm, dlgm = _run_lde_json([f_lgm], "top")
            self.assertEqual(plgm.returncode, 0, plgm.stdout + plgm.stderr)
            self.assertNotAlmostEqual(_ep_delays(dlgm)["top.y"], 20.0, places=2)
            self.assertLess(_ep_delays(dlgm)["top.y"], 20.0)

            f_lgm2 = os.path.join(td, "lg_res_k_bits_mul.sv")
            _write_file(
                f_lgm2,
                "module top #(parameter int K = 32) (input logic [31:0] ia, ib, output logic [31:0] y);\n"
                "  for (genvar j = 0; j < 1; j++) begin : g\n"
                "    localparam int P = 1;\n"
                "    typedef logic [15:0] u;\n"
                "    localparam int K = $bits(u);\n"
                "    typedef logic [K-1:0] tt;\n"
                "    tt x, z;\n"
                "    assign x = ia; assign z = ib; assign y = x * z;\n"
                "  end\n"
                "endmodule\n",
            )
            plgm2, dlgm2 = _run_lde_json([f_lgm2], "top")
            self.assertEqual(plgm2.returncode, 0, plgm2.stdout + plgm2.stderr)
            self.assertAlmostEqual(_ep_delays(dlgm2)["top.y"], 16.0, places=2)

            # KEEP-R17R5-1: _eval_block_lps_with_bits must pop own localparam names before pass 1.
            for label, sv_txt, mode in (
                (
                    "loopgen_unres_lp_outer_tt_inner_lp",
                    "module top #(parameter int K = 32) (input logic [63:0] ia, output logic [63:0] y);\n"
                    "  typedef logic [31:0] tt;\n"
                    "  for (genvar j = 0; j < 1; j++) begin : g\n"
                    "    localparam int P = 1;\n"
                    "    typedef logic [7:0] u [2];\n"
                    "    localparam int K = $bits(u);\n"
                    "    typedef logic [K-1:0] tt;\n"
                    "    localparam int M = $bits(tt);\n"
                    "    for (genvar i = 0; i < M; i++) begin : gi\n"
                    "      assign y[i] = ia[i] ^ ia[i+1];\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                    "no32",
                ),
                (
                    "gb_unres_lp_no_outer_tt_inner_lp",
                    "module top #(parameter int K = 32) (input logic [63:0] ia, output logic [63:0] y);\n"
                    "  if (1) begin : g\n"
                    "    localparam int P = 1;\n"
                    "    typedef logic [7:0] u [2];\n"
                    "    localparam int K = $bits(u);\n"
                    "    typedef logic [K-1:0] tt;\n"
                    "    localparam int M = $bits(tt);\n"
                    "    for (genvar i = 0; i < M; i++) begin : gi\n"
                    "      assign y[i] = ia[i] ^ ia[i+1];\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                    "no32",
                ),
                (
                    "lg_unres_k_non_bits_shadow_tt",
                    "module top #(parameter int K = 32) (input logic [63:0] ia, output logic [63:0] y);\n"
                    "  for (genvar j = 0; j < 1; j++) begin : g\n"
                    "    localparam int K = 8 + 8;\n"
                    "    typedef logic [K-1:0] tt;\n"
                    "    localparam int M = $bits(tt);\n"
                    "    for (genvar i = 0; i < M; i++) begin : gi\n"
                    "      assign y[i] = ia[i] ^ ia[i+1];\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                    "exact16",
                ),
                (
                    "lg_res_k_bits_inner_M",
                    "module top #(parameter int K = 32) (input logic [63:0] ia, output logic [63:0] y);\n"
                    "  for (genvar j = 0; j < 1; j++) begin : g\n"
                    "    typedef logic [15:0] u;\n"
                    "    localparam int K = $bits(u);\n"
                    "    typedef logic [K-1:0] tt;\n"
                    "    localparam int M = $bits(tt);\n"
                    "    for (genvar i = 0; i < M; i++) begin : gi\n"
                    "      assign y[i] = ia[i] ^ ia[i+1];\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                    "exact16",
                ),
            ):
                f_r5 = os.path.join(td, f"{label}.sv")
                _write_file(f_r5, sv_txt)
                pr5, dr5 = _run_lde_json([f_r5], "top")
                self.assertEqual(pr5.returncode, 0, f"{label}: {pr5.stdout}{pr5.stderr}")
                eps_r5 = _ep_delays(dr5)
                if mode == "no32":
                    self.assertNotIn("top.y[31]", eps_r5, label)
                    self.assertNotEqual(len(eps_r5), 32, label)
                else:
                    self.assertEqual(sorted(eps_r5.keys()), sorted(f"top.y[{i}]" for i in range(16)), label)
                    for i in range(16):
                        self.assertAlmostEqual(eps_r5[f"top.y[{i}]"], 1.6, places=2, msg=label)

        if SRC not in sys.path:
            sys.path.insert(0, SRC)
        import pyslang.syntax as ps
        import ast_extract
        import fo4_state

        def _mod_json(sv_text):
            tree = json.loads(ps.SyntaxTree.fromText(sv_text).root.to_json())
            return (
                tree if tree.get("kind") == "ModuleDeclaration"
                else next(m for m in tree["members"] if m.get("kind") == "ModuleDeclaration")
            )

        # Direct unit checks with cm = {"__bits__tt": 32}.
        for label, inner_td in (
            ("unpacked", "typedef logic [7:0] tt [2];"),
            ("unres_packed", "typedef logic [UNK-1:0] tt;"),
        ):
            fo4_state.reset_global_state()
            fo4_state._CUR_MODULE[0] = "top"
            sv_u = (
                "module top;\n"
                "  typedef logic [31:0] tt;\n"
                "  if (1) begin : g\n"
                f"    {inner_td}\n"
                "    localparam int M = $bits(tt);\n"
                "    logic [M-1:0] w;\n"
                "  end\n"
                "endmodule\n"
            )
            mod_j = _mod_json(sv_u)
            gb = next(
                m for m in mod_j["members"]
                if m.get("kind") == "IfGenerate"
            )["block"]["members"]
            tds = ast_extract._collect_block_typedefs(gb)
            lps = ast_extract._w31_scope_lps_typed(gb)
            vals, unres = ast_extract._eval_block_lps_with_bits(lps, tds, {"__bits__tt": 32})
            self.assertEqual(vals, {}, label)
            self.assertEqual(unres, ["M"], label)
            ast_extract.extract_decl_widths(mod_j, "top", {"__bits__tt": 32})
            self.assertNotEqual(fo4_state._R3_PARAMS.get("top", {}).get("M"), 32, label)
            self.assertNotEqual(fo4_state._R3_DECL.get("top", {}).get("w"), ((32,), 0, None), label)

        # Outer _ENCL_TYPEDEF_STACK unresolved shadow must also block __bits__tt leak.
        fo4_state.reset_global_state()
        fo4_state._CUR_MODULE[0] = "top"
        sv_enc = (
            "module top;\n"
            "  typedef logic [UNK-1:0] tt;\n"
            "  localparam int M = $bits(tt);\n"
            "endmodule\n"
        )
        m_enc = _mod_json(sv_enc)
        enc_tds = ast_extract._collect_block_typedefs(m_enc["members"])
        enc_lps = ast_extract._w31_scope_lps_typed(m_enc["members"])
        fo4_state._ENCL_TYPEDEF_STACK.append((enc_tds, {}))
        try:
            vals, unres = ast_extract._eval_block_lps_with_bits(enc_lps, [], {"__bits__tt": 32})
        finally:
            fo4_state._ENCL_TYPEDEF_STACK.pop()
        self.assertEqual(vals, {})
        self.assertEqual(unres, ["M"])

        # NOTE-R17R2-2: struct vs union with identical member signatures must poison to "__CONFLICT__".
        fo4_state.reset_global_state()
        sv_su = (
            "module m_su;\n"
            "  always_comb begin typedef struct packed { logic [15:0] a; logic [15:0] b; } s_t; s_t x; end\n"
            "  always_comb begin typedef union packed { logic [15:0] a; logic [15:0] b; } s_t; s_t x; end\n"
            "endmodule\n"
        )
        ast_extract.extract_decl_widths(_mod_json(sv_su), "m_su", {})
        self.assertEqual(fo4_state._R3_DECL["m_su"]["x"], "__CONFLICT__")


if __name__ == "__main__":
    unittest.main()
