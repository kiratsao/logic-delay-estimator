#!/usr/bin/env python3
"""PR #2 Round 16 review regression suite (KEEP-50..52, KEEP-49, KEEP-48 residual)."""

import json
import os
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")


def _run_lde_json(sv_files, top, extra_args=(), max_paths="100000", timeout_s=45):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r16_") as td:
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


def _paths_by_ep(data):
    out = {}
    for p in (data or {}).get("paths") or []:
        ep = p.get("endpoint")
        val = p.get("comb_fo4")
        if ep is None:
            continue
        if ep not in out or (val is not None and (out[ep].get("comb_fo4") or -1.0) < val):
            out[ep] = p
    return out


def _write_file(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    return path


class TestPr2ReviewRound16(unittest.TestCase):
    def test_keep50_package_qualified_params(self):
        with tempfile.TemporaryDirectory(prefix="lde_r16_k50_") as td:
            # Header parameter initialized from pkg::PARAM.
            sv_hdr = _write_file(
                os.path.join(td, "k50_hdr.sv"),
                "package p; localparam int W = 32; endpackage\n"
                "module top #(parameter int W = p::W)(input logic [W-1:0] a, b, output logic y);\n"
                "  always_comb begin automatic logic [W-1:0] t; t = a + b; y = ^t; end\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_hdr], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], 17.5, places=1)
            log = proc.stdout + proc.stderr
            self.assertNotIn("param-unresolved", log)

            # Body localparam 64-bit from cfg_pkg::DATA_W.
            sv_lp64 = _write_file(
                os.path.join(td, "k50_lp64.sv"),
                "package cfg_pkg; localparam int DATA_W = 64; endpackage\n"
                "module top (input logic [63:0] a, b, output logic y);\n"
                "  localparam int DATA_W = cfg_pkg::DATA_W;\n"
                "  logic [DATA_W-1:0] t;\n"
                "  assign t = a ^ b;\n"
                "  assign y = ^t;\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_lp64], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], 10.6, places=1)

            # import p::*; combined with #(parameter int W = p::W) and W = p::W + 1.
            sv_expr = _write_file(
                os.path.join(td, "k50_expr.sv"),
                "package p; localparam int W = 31; endpackage\n"
                "module top import p::*; #(parameter int W = p::W + 1)\n"
                "  (input logic [W-1:0] a, b, output logic y);\n"
                "  logic [W-1:0] t; assign t = a + b; assign y = ^t;\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_expr], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], 17.5, places=1)

            # Child instantiated twice: default (p::W=32) and override (#(.W(16))).
            sv_child = _write_file(
                os.path.join(td, "k50_child.sv"),
                "package p; localparam int W = 32; endpackage\n"
                "module ch #(parameter int W = p::W)(input logic [W-1:0] a, b, output logic y);\n"
                "  logic [W-1:0] t; assign t = a + b; assign y = ^t;\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic y_def, y_16);\n"
                "  ch u_def(.a(a), .b(b), .y(y_def));\n"
                "  ch #(.W(16)) u_16(.a(a[15:0]), .b(b[15:0]), .y(y_16));\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_child], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y_def"]["comb_fo4"], 17.5, places=1)
            self.assertGreaterEqual(eps["top.y_16"]["comb_fo4"], 13.0)

            # Struct field sized by p::W.
            sv_st = _write_file(
                os.path.join(td, "k50_st.sv"),
                "package p; localparam int W = 32; endpackage\n"
                "module top #(parameter int W = p::W)(input logic [W-1:0] a, b, output logic y);\n"
                "  typedef struct packed { logic [W-1:0] d; } s_t;\n"
                "  s_t s; assign s.d = a + b; assign y = ^s.d;\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_st], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], 17.5, places=1)

            # Out-of-order package-to-package dependency (NOTE-114) and CU localparam.
            f_use = _write_file(
                os.path.join(td, "a_use.sv"),
                "package use_pkg; localparam int W = base_pkg::W; endpackage\n",
            )
            f_base = _write_file(
                os.path.join(td, "b_base.sv"),
                "package base_pkg; localparam int W = 32; endpackage\n",
            )
            f_top = _write_file(
                os.path.join(td, "c_top.sv"),
                "localparam int CU_W = use_pkg::W;\n"
                "module top(input logic [CU_W-1:0] a, b, output logic y);\n"
                "  logic [CU_W-1:0] t; assign t = a + b; assign y = ^t;\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([f_use, f_base, f_top], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], 17.5, places=1)

    def test_keep51_nested_scope_imports(self):
        with tempfile.TemporaryDirectory(prefix="lde_r16_k51_") as td:
            sv = _write_file(
                os.path.join(td, "k51.sv"),
                "package p; localparam int W = 32; endpackage\n"
                "module top (input logic [31:0] a, b, output logic y, y1);\n"
                "  if (1) begin : g\n"
                "    import p::*;\n"
                "    always_comb begin\n"
                "      automatic logic [W-1:0] t;\n"
                "      t = a + b;\n"
                "      y = ^t;\n"
                "    end\n"
                "  end\n"
                "  always_comb begin : blk\n"
                "    import p::W;\n"
                "    automatic logic [W-1:0] t;\n"
                "    t = a ^ b;\n"
                "    y1 = |t;\n"
                "  end\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 17.5, places=1)
            self.assertAlmostEqual(eps["top.y1"]["comb_fo4"], 17.5, places=1)

            # Nested block isolation and localparam shadowing.
            sv_iso = _write_file(
                os.path.join(td, "k51_iso.sv"),
                "package p; localparam int W = 32; endpackage\n"
                "module top #(parameter int W = 8)\n"
                "  (input logic [31:0] a, b, output logic y_imp, y_outer, y_sh);\n"
                "  if (1) begin : g_imp\n"
                "    import p::*;\n"
                "    always_comb begin\n"
                "      automatic logic [W-1:0] t_imp;\n"
                "      t_imp = a + b;\n"
                "      y_imp = ^t_imp;\n"
                "    end\n"
                "  end\n"
                "  if (1) begin : g_out\n"
                "    always_comb begin\n"
                "      automatic logic [W-1:0] t_out;\n"
                "      t_out = a[W-1:0] + b[W-1:0];\n"
                "      y_outer = ^t_out;\n"
                "    end\n"
                "  end\n"
                "  if (1) begin : g_sh\n"
                "    import p::*;\n"
                "    localparam int W = 8;\n"
                "    always_comb begin\n"
                "      automatic logic [W-1:0] t_sh;\n"
                "      t_sh = a[W-1:0] + b[W-1:0];\n"
                "      y_sh = ^t_sh;\n"
                "    end\n"
                "  end\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_iso], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y_imp"]["comb_fo4"], 17.5, places=1)
            self.assertAlmostEqual(eps["top.y_outer"]["comb_fo4"], 10.5, places=1)
            self.assertAlmostEqual(eps["top.y_sh"]["comb_fo4"], 10.5, places=1)

            # Generate-block localparam W=8 overrides both imported p::W=32 and module W=32.
            sv_gsh = _write_file(
                os.path.join(td, "k51_gen_shadow.sv"),
                "package p; localparam int W = 32; endpackage\n"
                "module top #(parameter int W = 32)\n"
                "  (input logic [31:0] a, b, output logic y);\n"
                "  if (1) begin : g_sh\n"
                "    import p::*;\n"
                "    localparam int W = 8;\n"
                "    always_comb begin\n"
                "      automatic logic [W-1:0] t;\n"
                "      t = a[W-1:0] + b[W-1:0];\n"
                "      y = ^t;\n"
                "    end\n"
                "  end\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_gsh], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], 10.5, places=1)

            # Procedural-block localparam W=8 overrides imported p::W=32.
            sv_psh = _write_file(
                os.path.join(td, "k51_proc_shadow.sv"),
                "package p; localparam int W = 32; endpackage\n"
                "module top (input logic [31:0] a, b, output logic y);\n"
                "  always_comb begin : blk\n"
                "    import p::*;\n"
                "    localparam int W = 8;\n"
                "    automatic logic [W-1:0] t;\n"
                "    t = a[W-1:0] + b[W-1:0];\n"
                "    y = ^t;\n"
                "  end\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_psh], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], 10.5, places=1)

            # Partial-psig child preserves imported A=p::W=32 across overrides of B.
            sv_ppsig = _write_file(
                os.path.join(td, "k51_partial_psig.sv"),
                "package p; localparam int W = 32; endpackage\n"
                "module ch import p::*; #(parameter int A = W, parameter int B = 8)\n"
                "  (input logic [A-1:0] a, b, output logic y);\n"
                "  logic [A-1:0] t;\n"
                "  assign t = a + b;\n"
                "  assign y = ^t;\n"
                "endmodule\n"
                "module top (input logic [31:0] a, b, output logic y0, y1);\n"
                "  ch #(.B(4)) u0(.a(a), .b(b), .y(y0));\n"
                "  ch #(.B(8)) u1(.a(a), .b(b), .y(y1));\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_ppsig], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y0"]["comb_fo4"], 17.5, places=1)
            self.assertAlmostEqual(eps["top.y1"]["comb_fo4"], 17.5, places=1)

            # KEEP-54 Repro A: explicit import beats later wildcard (SV LRM 26.3).
            sv_exp_wild_proc = _write_file(
                os.path.join(td, "k54_exp_wild_proc.sv"),
                "package p1; localparam int W = 2; endpackage\n"
                "package p2; localparam int W = 6; endpackage\n"
                "module top(input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin : blk\n"
                "    import p1::W;\n"
                "    import p2::*;\n"
                "    c = d; i = 0; while (i < W) begin v = c * m[i*8+:8]; c = v; i = i + 1; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_exp_wild_proc], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], 48.0, places=1)

            # KEEP-54 Repro A via _walk_const_for_item (const-for feature triggers it).
            sv_exp_wild_cf = _write_file(
                os.path.join(td, "k54_exp_wild_cf.sv"),
                "package p1; localparam int W = 2; endpackage\n"
                "package p2; localparam int W = 6; endpackage\n"
                "module top(input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin : blk\n"
                "    int k = 0;\n"
                "    import p1::W;\n"
                "    import p2::*;\n"
                "    c = d; i = k; while (i < W) begin v = c * m[i*8+:8]; c = v; i = i + 1; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_exp_wild_cf], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], 48.0, places=1)

            # KEEP-54 Repro A inside CaseStatement arm.
            sv_exp_wild_case = _write_file(
                os.path.join(td, "k54_exp_wild_case.sv"),
                "package p1; localparam int W = 2; endpackage\n"
                "package p2; localparam int W = 6; endpackage\n"
                "module top(input logic [63:0] a, b, input logic [7:0] d, e, input logic [1:0] s, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin\n"
                "    c = d;\n"
                "    case (s)\n"
                "      2'd0: begin\n"
                "        import p1::W;\n"
                "        import p2::*;\n"
                "        i = 0; while (i < W) begin v = c * m[i*8+:8]; c = v; i = i + 1; end\n"
                "      end\n"
                "      default: c = e;\n"
                "    endcase\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_exp_wild_case], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], 49.7, places=1)

            # KEEP-54 Repro B: block-local localparam beats later wildcard import.
            for tag, decl_line, exp_fn, exp_v in [
                ("proc", "", "c = d; i = 0;", 48.0),
                ("cf", "int k = 0; ", "c = d; i = k;", 48.0),
            ]:
                sv_lp_imp = _write_file(
                    os.path.join(td, f"k54_lp_before_imp_{tag}.sv"),
                    "package p; localparam int W = 6; endpackage\n"
                    "module top(input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                    "  logic [63:0] m; assign m = a * b;\n"
                    "  logic [7:0] c, v; int i;\n"
                    "  always_comb begin : blk\n"
                    f"    {decl_line}localparam int W = 2;\n"
                    "    import p::*;\n"
                    f"    {exp_fn} while (i < W) begin v = c * m[i*8+:8]; c = v; i = i + 1; end\n"
                    "  end\n"
                    "  assign y = c;\n"
                    "endmodule\n",
                )
                proc, data = _run_lde_json([sv_lp_imp], "top")
                self.assertEqual(proc.returncode, 0, (tag, proc.stderr))
                self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], exp_v, places=1, msg=tag)

            sv_lp_imp_case = _write_file(
                os.path.join(td, "k54_lp_before_imp_case.sv"),
                "package p; localparam int W = 6; endpackage\n"
                "module top(input logic [63:0] a, b, input logic [7:0] d, e, input logic [1:0] s, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin\n"
                "    c = d;\n"
                "    case (s)\n"
                "      2'd0: begin\n"
                "        localparam int W = 2;\n"
                "        import p::*;\n"
                "        i = 0; while (i < W) begin v = c * m[i*8+:8]; c = v; i = i + 1; end\n"
                "      end\n"
                "      default: c = e;\n"
                "    endcase\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_lp_imp_case], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], 49.7, places=1)

            # Conflicting wildcards: unique B=2 resolves; conflicting W is dropped (not last-wins).
            sv_two_wild = _write_file(
                os.path.join(td, "k54_two_wild.sv"),
                "package p1; localparam int W = 2; localparam int B = 2; endpackage\n"
                "package p2; localparam int W = 6; endpackage\n"
                "module top(input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin : blk\n"
                "    import p1::*;\n"
                "    import p2::*;\n"
                "    c = d; i = 0; while (i < B) begin v = c * m[i*8+:8]; c = v; i = i + 1; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_two_wild], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], 48.0, places=1)

            # KEEP-55: explicit import of non-int / 4-state package param must fail closed,
            # never falling through to wildcard import or CU-scope parameter.
            k55_cases = [
                (
                    "k55_proc_real",
                    "package p1; localparam real W = 2.0; endpackage\n"
                    "package p2; localparam int W = 6; endpackage\n"
                    "module top(input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                    "  logic [63:0] m; assign m = a * b;\n"
                    "  logic [7:0] c, v; int i;\n"
                    "  always_comb begin : blk\n"
                    "    import p1::W; import p2::*;\n"
                    "    c = d; i = 0; while (i < int'(W)) begin v = c * m[i*8+:8]; c = v; i = i + 1; end\n"
                    "  end\n"
                    "  assign y = c;\n"
                    "endmodule\n",
                ),
                (
                    "k55_proc_4state",
                    "package p1; localparam logic [3:0] W = 4'b10xx; endpackage\n"
                    "package p2; localparam int W = 6; endpackage\n"
                    "module top(input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                    "  logic [63:0] m; assign m = a * b;\n"
                    "  logic [7:0] c, v; int i;\n"
                    "  always_comb begin : blk\n"
                    "    import p1::W; import p2::*;\n"
                    "    c = d; i = 0; while (i < W) begin v = c * m[i*8+:8]; c = v; i = i + 1; end\n"
                    "  end\n"
                    "  assign y = c;\n"
                    "endmodule\n",
                ),
                (
                    "k55_gen_4state",
                    "package p1; localparam logic [3:0] W = 4'b10xx; endpackage\n"
                    "package p2; localparam int W = 6; endpackage\n"
                    "module top(input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                    "  logic [63:0] m; assign m = a * b;\n"
                    "  logic [7:0] c, v; int i;\n"
                    "  if (1) begin : g\n"
                    "    import p1::W; import p2::*;\n"
                    "    localparam int B = int'(W);\n"
                    "    always_comb begin c = d; i = 0; while (i < B) begin v = c * m[i*8+:8]; c = v; i = i + 1; end end\n"
                    "  end\n"
                    "  assign y = c;\n"
                    "endmodule\n",
                ),
                (
                    "k55_mod_hdr_wild",
                    "package p1; localparam logic [3:0] W = 4'b10xx; endpackage\n"
                    "package p2; localparam int W = 6; endpackage\n"
                    "module top import p1::W, p2::*; (input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                    "  logic [63:0] m; assign m = a * b;\n"
                    "  logic [7:0] c, v; int i;\n"
                    "  always_comb begin c = d; i = 0; while (i < W) begin v = c * m[i*8+:8]; c = v; i = i + 1; end end\n"
                    "  assign y = c;\n"
                    "endmodule\n",
                ),
                (
                    "k55_mod_hdr_cu",
                    "package p1; localparam logic [3:0] W = 4'b10xx; endpackage\n"
                    "localparam int W = 4;\n"
                    "module top import p1::W; (input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                    "  logic [63:0] m; assign m = a * b;\n"
                    "  logic [7:0] c, v; int i;\n"
                    "  always_comb begin c = d; i = 0; while (i < W) begin v = c * m[i*8+:8]; c = v; i = i + 1; end end\n"
                    "  assign y = c;\n"
                    "endmodule\n",
                ),
                (
                    "k55_pkg_reexport",
                    "package p1; localparam real W = 2.0; endpackage\n"
                    "package p2; localparam int W = 6; endpackage\n"
                    "package p_re; import p1::W; import p2::*; export *::*; endpackage\n"
                    "module top import p_re::*; (input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                    "  logic [63:0] m; assign m = a * b;\n"
                    "  logic [7:0] c, v; int i;\n"
                    "  always_comb begin c = d; i = 0; while (i < int'(W)) begin v = c * m[i*8+:8]; c = v; i = i + 1; end end\n"
                    "  assign y = c;\n"
                    "endmodule\n",
                ),
                (
                    "k55_cu_import",
                    "package p1; localparam real W = 2.0; endpackage\n"
                    "package p2; localparam int W = 6; endpackage\n"
                    "import p1::W;\n"
                    "import p2::*;\n"
                    "module top(input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                    "  logic [63:0] m; assign m = a * b;\n"
                    "  logic [7:0] c, v; int i;\n"
                    "  always_comb begin c = d; i = 0; while (i < int'(W)) begin v = c * m[i*8+:8]; c = v; i = i + 1; end end\n"
                    "  assign y = c;\n"
                    "endmodule\n",
                ),
            ]
            for name, src in k55_cases:
                sv_k55 = _write_file(os.path.join(td, f"{name}.sv"), src)
                proc, data = _run_lde_json([sv_k55], "top")
                self.assertEqual(proc.returncode, 0, (name, proc.stderr))
                self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], 63.3, places=1, msg=name)
                log = proc.stdout + proc.stderr
                has_warn = any("while" in ln.lower() and "unresolved" in ln.lower() for ln in log.splitlines())
                self.assertTrue(has_warn, (name, log))

    def test_keep52_branch_loop_after_conditional_write_no_cycle(self):
        cases = [
            (
                "if_while",
                35.4,
                "module top(input logic [63:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0; if (e[0]) c = e;\n"
                "    if (e[1]) begin while (i < 2) begin c = c + m[i*8+:8]; i = i + 1; end end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "else_while",
                123.4,
                "module top(input logic [63:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0; if (e[0]) c = e;\n"
                "    else begin while (i < 8) begin v = c * m[i*8+:8]; c = v; i = i + 1; end end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "if_repeat",
                35.4,
                "module top(input logic [63:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c;\n"
                "  always_comb begin\n"
                "    c = d; if (e[0]) c = e;\n"
                "    if (e[1]) begin repeat (2) begin c = c + m[7:0]; end end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "if_dowhile",
                35.4,
                "module top(input logic [63:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0; if (e[0]) c = e;\n"
                "    if (e[1]) begin do begin c = c + m[i*8+:8]; i = i + 1; end while (i < 2); end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
        ]
        with tempfile.TemporaryDirectory(prefix="lde_r16_k52_") as td:
            for name, exp, src in cases:
                sv = _write_file(os.path.join(td, f"{name}.sv"), src)
                proc, data = _run_lde_json([sv], "top")
                self.assertEqual(proc.returncode, 0, (name, proc.stderr))
                self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], exp, places=1, msg=name)

        # NOTE-1: _snapshot_mux_for_ssa must clone all mutable ArtificialMux lists.
        if SRC not in sys.path:
            sys.path.insert(0, SRC)
        import ast_extract
        mux = {
            "kind": "ArtificialMux",
            "branches": [{"kind": "IntegerLiteralExpression"}],
            "selects": [{"kind": "IdentifierName"}],
            "branch_origins": ["a"],
            "__loop_jump_conds": ["j0"],
        }
        snap = ast_extract._snapshot_mux_for_ssa(mux)
        for lk in ("branches", "selects", "branch_origins", "__loop_jump_conds"):
            self.assertIsNot(snap[lk], mux[lk], lk)
            mux[lk].append("mut")
            self.assertEqual(len(snap[lk]), 1, lk)

    def test_keep49_remaining_forms_and_c4_fallback(self):
        cases = [
            (
                "while_in_for",
                120.0,
                False,
                "module top(input logic clk, input logic [63:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int j;\n"
                "  always_comb begin\n"
                "    c = d;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      j = 0; while (j < 2) begin v = c * m[(i*2+j)*8+:8]; c = v; j = j + 1; end\n"
                "    end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "while_pkg_bound",
                120.0,
                False,
                "package pk; parameter int N = 8; endpackage\n"
                "module top(input logic clk, input logic [63:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0; while (i < pk::N) begin v = c * m[i*8+:8]; c = v; i = i + 1; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "while_cu_bound",
                120.0,
                False,
                "localparam int CU_N = 8;\n"
                "module top(input logic clk, input logic [63:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0; while (i < CU_N) begin v = c * m[i*8+:8]; c = v; i = i + 1; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "while_in_case_preinit",
                121.7,
                False,
                "module top(input logic [63:0] a, b, input logic [7:0] d, e, input logic [1:0] s, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0;\n"
                "    case (s)\n"
                "      2'd0: while (i < 8) begin v = c * m[i*8+:8]; c = v; i = i + 1; end\n"
                "      default: c = e;\n"
                "    endcase\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "while_in_case_arminit",
                121.7,
                False,
                "module top(input logic [63:0] a, b, input logic [7:0] d, e, input logic [1:0] s, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin\n"
                "    c = d;\n"
                "    case (s)\n"
                "      2'd0: begin i = 0; while (i < 8) begin v = c * m[i*8+:8]; c = v; i = i + 1; end end\n"
                "      default: c = e;\n"
                "    endcase\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "while_in_if_init",
                121.7,
                False,
                "module top(input logic [63:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin\n"
                "    c = d;\n"
                "    if (e[0]) begin i = 0; while (i < 8) begin v = c * m[i*8+:8]; c = v; i = i + 1; end end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "while_step_mul2",
                120.0,
                False,
                "module top(input logic clk, input logic [63:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 1; while (i < 256) begin v = c * m[7:0]; c = v; i = i * 2; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "while_step_shl1",
                120.0,
                False,
                "module top(input logic clk, input logic [63:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 1; while (i < 256) begin v = c * m[7:0]; c = v; i <<= 1; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "while_step_shr1",
                120.0,
                False,
                "module top(input logic clk, input logic [63:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 128; while (i > 0) begin v = c * m[7:0]; c = v; i >>= 1; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "while_step_div2",
                120.0,
                False,
                "module top(input logic clk, input logic [63:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 128; while (i > 0) begin v = c * m[7:0]; c = v; i = i / 2; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "while_step_div_assign",
                120.0,
                False,
                "module top(input logic clk, input logic [63:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 128; while (i > 0) begin v = c * m[7:0]; c = v; i /= 2; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "dowhile_step_div2",
                120.0,
                False,
                "module top(input logic clk, input logic [63:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 128; do begin v = c * m[7:0]; c = v; i = i / 2; end while (i > 0);\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "while_step_div2_ne",
                108.0,
                False,
                "module top(input logic clk, input logic [63:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 128; while (i != 1) begin v = c * m[7:0]; c = v; i = i / 2; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "while_seq_reinit",
                120.0,
                False,
                "module top(input logic clk, input logic [63:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0; while (i < 4) begin v = c * m[i*8+:8]; c = v; i = i + 1; end\n"
                "    i = 0; while (i < 4) begin v = c * m[(i+4)*8+:8]; c = v; i = i + 1; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "while_unbounded_c4",
                63.3,
                True,
                "module top(input logic [63:0] a, b, input logic [7:0] d, k, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0; while (i < k) begin v = c * m[i*8+:8]; c = v; i = i + 1; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "while_in_case_unbounded",
                57.3,
                True,
                "module top(input logic [63:0] a, b, input logic [7:0] d, e, k, input logic [1:0] s, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0;\n"
                "    case (s)\n"
                "      2'd0: while (i < k) begin v = c * m[i*8+:8]; c = v; i = i + 1; end\n"
                "      default: c = e;\n"
                "    endcase\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
        ]
        with tempfile.TemporaryDirectory(prefix="lde_r16_k49_") as td:
            for name, exp, expect_warn, src in cases:
                sv = _write_file(os.path.join(td, f"{name}.sv"), src)
                proc, data = _run_lde_json([sv], "top")
                self.assertEqual(proc.returncode, 0, (name, proc.stderr))
                val = _paths_by_ep(data)["top.y"]["comb_fo4"]
                if expect_warn:
                    self.assertGreaterEqual(val, exp, name)
                else:
                    self.assertAlmostEqual(val, exp, places=1, msg=name)
                log = proc.stdout + proc.stderr
                has_warn = any("while" in ln.lower() and "unresolved" in ln.lower() for ln in log.splitlines())
                self.assertEqual(has_warn, expect_warn, (name, log))

    def test_keep48_late_data_arm_and_parallel_mux_invariance(self):
        with tempfile.TemporaryDirectory(prefix="lde_r16_k48_") as td:
            # N=8 function priority loop, late data in first written arm (8 muxes follow).
            sv_fn = _write_file(
                os.path.join(td, "k48_fn.sv"),
                "module top(input logic [31:0] a, b, input logic [7:0] sel, input logic [63:0] din,\n"
                "           input logic [7:0] dflt, output logic [7:0] y);\n"
                "  logic [7:0] lated; assign lated = a[7:0] * b[7:0];\n"
                "  logic [63:0] d;\n"
                "  assign d[0+:8] = lated + din[0+:8];\n"
                "  assign d[8+:8] = din[8+:8];\n"
                "  assign d[16+:8] = din[16+:8];\n"
                "  assign d[24+:8] = din[24+:8];\n"
                "  assign d[32+:8] = din[32+:8];\n"
                "  assign d[40+:8] = din[40+:8];\n"
                "  assign d[48+:8] = din[48+:8];\n"
                "  assign d[56+:8] = din[56+:8];\n"
                "  function automatic logic [7:0] f(input logic [7:0] s, input logic [63:0] d, input logic [7:0] z);\n"
                "    logic [7:0] r; r = z;\n"
                "    for (int i = 0; i < 8; i++) if (s[i]) r = d[i*8+:8];\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(sel, d, dflt);\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_fn], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], 31.6, places=1)

            # N=16 plain nested ternary, late data in last arm.
            arms = "".join(f"sel[{i}] ? din[{i*8}+:8] : " for i in range(16))
            sv_tern = _write_file(
                os.path.join(td, "k48_tern16.sv"),
                "module top(input logic [7:0] a, b, input logic [15:0] sel, input logic [127:0] din,\n"
                "           output logic [7:0] y);\n"
                "  logic [7:0] lated; assign lated = (a * b) + 8'd1;\n"
                f"  assign y = {arms}lated;\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_tern], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], 45.2, places=1)

            # Parallel mux (unique case one-hot) must remain log-depth, not serialized.
            case_arms = "".join(f"    (16'd1 << {i}): y = din[{i*8}+:8];\n" for i in range(16))
            sv_par = _write_file(
                os.path.join(td, "k48_par.sv"),
                "module top(input logic [15:0] sel, input logic [127:0] din, output logic [7:0] y);\n"
                "  always_comb begin\n"
                "    y = 8'd0;\n"
                "    unique case (sel)\n"
                f"{case_arms}"
                "      default: y = 8'd0;\n"
                "    endcase\n"
                "  end\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv_par], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertLess(_paths_by_ep(data)["top.y"]["comb_fo4"], 12.0)

    def test_determinism_cache_and_workers(self):
        with tempfile.TemporaryDirectory(prefix="lde_r16_det_") as td:
            cpath = os.path.join(td, "r16.cache")
            sv = _write_file(
                os.path.join(td, "det.sv"),
                "package pk; localparam int W = 32; localparam int N = 4; endpackage\n"
                "module top #(parameter int W = pk::W)\n"
                "  (input logic [W-1:0] a, b, input logic [7:0] d, e, output logic y, output logic [7:0] yc);\n"
                "  if (1) begin : g\n"
                "    import pk::*;\n"
                "    always_comb begin automatic logic [W-1:0] t; t = a + b; y = ^t; end\n"
                "  end\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0; if (e[0]) c = e;\n"
                "    else while (i < pk::N) begin c = c + a[7:0]; i = i + 1; end\n"
                "  end\n"
                "  assign yc = c;\n"
                "endmodule\n",
            )
            p1, d1 = _run_lde_json([sv], "top")
            p2, d2 = _run_lde_json([sv], "top", extra_args=["--cache", cpath])
            p3, d3 = _run_lde_json([sv], "top", extra_args=["--cache", cpath])
            p4, d4 = _run_lde_json([sv], "top", extra_args=["--workers", "2"])
            for p in (p1, p2, p3, p4):
                self.assertEqual(p.returncode, 0, p.stderr)
            e1 = {k: v["comb_fo4"] for k, v in _paths_by_ep(d1).items()}
            for di in (d2, d3, d4):
                ei = {k: v["comb_fo4"] for k, v in _paths_by_ep(di).items()}
                self.assertEqual(e1, ei)


if __name__ == "__main__":
    unittest.main()
