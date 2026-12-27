#!/usr/bin/env python3
"""PR #2 Round 7 review regression suite (KEEP-27, KEEP-25/26 write, NOTE-46/47)."""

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


def _run_lde_json(sv_files, top, extra_args=(), env_extra=None):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r7_") as td:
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


def _write_file(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    return path


class PR2ReviewRound7Test(unittest.TestCase):
    def test_01_keep27a_genvar_covering_bounds_and_note47(self):
        with tempfile.TemporaryDirectory(prefix="lde_r7_k27a_") as td:
            # sumch with divergent N=g+1: must unroll covering bound N=4 (no top.u.c[i]).
            sumch = _write_file(
                os.path.join(td, "sumch.sv"),
                "module sumch #(parameter int N=4)(\n"
                "  input logic [31:0] a, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] c [N+1];\n"
                "  assign c[N] = a;\n"
                "  for (genvar i = 0; i < N; i++) begin : L\n"
                "    assign c[i] = c[i+1] + d;\n"
                "  end\n"
                "  assign y = c[0];\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] w [4];\n"
                "  for (genvar g = 0; g < 4; g++) begin : G\n"
                "    sumch #(.N(g+1)) u(.a, .d, .y(w[g]));\n"
                "  end\n"
                "  assign y = w[0] | w[1] | w[2] | w[3];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sumch], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 42.0, places=2)
            self.assertAlmostEqual(eps["top.u.y"]["comb_fo4"], 40.0, places=2)
            self.assertNotIn("top.u.c[i]", eps)

            # Unpacked output array y[4] with ascending c[i+1]=c[i]+d and y=c[P+1].
            yarr_asc = _write_file(
                os.path.join(td, "yarr_asc.sv"),
                "module sumch #(parameter int P=3)(\n"
                "  input logic [31:0] a, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] c [5];\n"
                "  assign c[0] = a;\n"
                "  for (genvar i = 0; i <= P; i++) begin : L\n"
                "    assign c[i+1] = c[i] + d;\n"
                "  end\n"
                "  assign y = c[P+1];\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, d,\n"
                "  output logic [31:0] y [4]\n"
                ");\n"
                "  for (genvar g = 0; g < 4; g++) begin : G\n"
                "    sumch #(.P(g)) u(.a, .d, .y(y[g]));\n"
                "  end\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([yarr_asc], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y[g]"]["comb_fo4"], 40.0, places=2)
            self.assertAlmostEqual(eps["top.u.y"]["comb_fo4"], 40.0, places=2)

            # Descending variant: c[P+1]=a; c[i]=c[i+1]+d; y=c[0].
            yarr_desc = _write_file(
                os.path.join(td, "yarr_desc.sv"),
                "module sumch #(parameter int P=3)(\n"
                "  input logic [31:0] a, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] c [5];\n"
                "  assign c[P+1] = a;\n"
                "  for (genvar i = 0; i <= P; i++) begin : L\n"
                "    assign c[i] = c[i+1] + d;\n"
                "  end\n"
                "  assign y = c[0];\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, d,\n"
                "  output logic [31:0] y [4]\n"
                ");\n"
                "  for (genvar g = 0; g < 4; g++) begin : G\n"
                "    sumch #(.P(g)) u(.a, .d, .y(y[g]));\n"
                "  end\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([yarr_desc], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y[g]"]["comb_fo4"], 40.0, places=2)
            self.assertAlmostEqual(eps["top.u.y"]["comb_fo4"], 40.0, places=2)

            # Non-trivial chain base c[N] = a * b.
            mul_base = _write_file(
                os.path.join(td, "mul_base.sv"),
                "module sumch #(parameter int N=4)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] c [N+1];\n"
                "  assign c[N] = a * b;\n"
                "  for (genvar i = 0; i < N; i++) begin : L\n"
                "    assign c[i] = c[i+1] + d;\n"
                "  end\n"
                "  assign y = c[0];\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] w [4];\n"
                "  for (genvar g = 0; g < 4; g++) begin : G\n"
                "    sumch #(.N(g+1)) u(.a, .b, .d, .y(w[g]));\n"
                "  end\n"
                "  assign y = w[0] | w[1] | w[2] | w[3];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([mul_base], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 62.0, places=2)

            # Distinct collapsed paths of same module with different N subsets ({1,2} vs {1,2,3,4})
            # must not cross-contaminate _PARTIAL_PSIG_CACHE.
            two_paths = _write_file(
                os.path.join(td, "two_paths.sv"),
                "module sumch #(parameter int N=4)(\n"
                "  input logic [31:0] a, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] c [N+1];\n"
                "  assign c[N] = a;\n"
                "  for (genvar i = 0; i < N; i++) begin : L\n"
                "    assign c[i] = c[i+1] + d;\n"
                "  end\n"
                "  assign y = c[0];\n"
                "endmodule\n"
                "module wrap2(input logic [31:0] a, d, output logic [31:0] y);\n"
                "  logic [31:0] w [2];\n"
                "  for (genvar g = 0; g < 2; g++) begin : G\n"
                "    sumch #(.N(g+1)) u(.a, .d, .y(w[g]));\n"
                "  end\n"
                "  assign y = w[0] | w[1];\n"
                "endmodule\n"
                "module wrap4(input logic [31:0] a, d, output logic [31:0] y);\n"
                "  logic [31:0] w [4];\n"
                "  for (genvar g = 0; g < 4; g++) begin : G\n"
                "    sumch #(.N(g+1)) u(.a, .d, .y(w[g]));\n"
                "  end\n"
                "  assign y = w[0] | w[1] | w[2] | w[3];\n"
                "endmodule\n"
                "module top(input logic [31:0] a, d, output logic [31:0] y2, y4);\n"
                "  wrap2 w2(.a, .d, .y(y2));\n"
                "  wrap4 w4(.a, .d, .y(y4));\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([two_paths], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y2"]["comb_fo4"], 21.0, places=2)
            self.assertAlmostEqual(eps["top.y4"]["comb_fo4"], 42.0, places=2)

            # NOTE-47: child loop needing larger trip count than default W=8 (up to W=32).
            n47 = _write_file(
                os.path.join(td, "n47.sv"),
                "module ch #(parameter int W=8)(\n"
                "  input logic [31:0] a, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] c [33];\n"
                "  assign c[0] = a;\n"
                "  for (genvar i = 0; i < W; i++) begin : L\n"
                "    assign c[i+1] = c[i] ^ d;\n"
                "  end\n"
                "  assign y = c[W];\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] w [4];\n"
                "  for (genvar g = 0; g < 4; g++) begin : G\n"
                "    ch #(.W(8*(g+1))) u(.a, .d, .y(w[g]));\n"
                "  end\n"
                "  assign y = w[0] | w[1] | w[2] | w[3];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([n47], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 53.2, places=2)
            self.assertAlmostEqual(eps["top.u.y"]["comb_fo4"], 51.2, places=2)

    def test_02_keep27b_procedural_loops_and_non_monotonic_bounds(self):
        with tempfile.TemporaryDirectory(prefix="lde_r7_k27b_") as td:
            # powch: two instances with same-label if/else generate conflict, procedural for-loop.
            powch = _write_file(
                os.path.join(td, "powch.sv"),
                "module powch #(parameter int N=4)(\n"
                "  input logic [31:0] a, b,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] z;\n"
                "  if (N > 2) begin : g assign z = a; end\n"
                "  else begin : g assign z = b; end\n"
                "  always_comb begin\n"
                "    y = z;\n"
                "    for (int i = 0; i < N; i++) y = y * b;\n"
                "  end\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b,\n"
                "  output logic [31:0] y0, y1\n"
                ");\n"
                "  powch #(.N(4)) u0(.a, .b, .y(y0));\n"
                "  powch #(.N(2)) u1(.a, .b, .y(y1));\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([powch], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y0"]["comb_fo4"], 40.0, places=2)
            self.assertAlmostEqual(eps["top.y1"]["comb_fo4"], 40.0, places=2)

            # Multiplier-chain variant c[i+1] = c[i] * b; assign y = c[4].
            mulchain = _write_file(
                os.path.join(td, "mulchain.sv"),
                "module ch #(parameter int P=4)(\n"
                "  input logic [31:0] a, b,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] c [5];\n"
                "  logic [31:0] z;\n"
                "  if (P > 2) begin : g assign z = a; end\n"
                "  else begin : g assign z = b; end\n"
                "  always_comb begin\n"
                "    c[0] = z;\n"
                "    for (int i = 0; i < P; i++) c[i+1] = c[i] * b;\n"
                "  end\n"
                "  assign y = c[4];\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b,\n"
                "  output logic [31:0] y0, y1\n"
                ");\n"
                "  ch u0(.a, .b, .y(y0));\n"
                "  ch #(.P(2)) u1(.a, .b, .y(y1));\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([mulchain], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y0"]["comb_fo4"], 80.0, places=2)
            self.assertAlmostEqual(eps["top.y1"]["comb_fo4"], 80.0, places=2)

            # Lower-bound N (i=N; i<4; i++), inverted bound (i<8-N), descending (i=N-1; i>=0; i--),
            # and non-dominated shifted-window generate loop (for i=P; i<P+1; i++).
            bounds_sv = _write_file(
                os.path.join(td, "bounds.sv"),
                "module lb #(parameter int N=3)(\n"
                "  input logic [31:0] a, b,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] z;\n"
                "  if (N > 1) begin : g assign z = a; end\n"
                "  else begin : g assign z = b; end\n"
                "  always_comb begin\n"
                "    y = z;\n"
                "    for (int i = N; i < 4; i++) y = y * b;\n"
                "  end\n"
                "endmodule\n"
                "module invb #(parameter int N=6)(\n"
                "  input logic [31:0] a, b,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] z;\n"
                "  if (N > 4) begin : g assign z = a; end\n"
                "  else begin : g assign z = b; end\n"
                "  always_comb begin\n"
                "    y = z;\n"
                "    for (int i = 0; i < 8 - N; i++) y = y * b;\n"
                "  end\n"
                "endmodule\n"
                "module desc #(parameter int N=2)(\n"
                "  input logic [31:0] a, b,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] z;\n"
                "  if (N > 2) begin : g assign z = a; end\n"
                "  else begin : g assign z = b; end\n"
                "  always_comb begin\n"
                "    y = z;\n"
                "    for (int i = N - 1; i >= 0; i--) y = y * b;\n"
                "  end\n"
                "endmodule\n"
                "module shiftw #(parameter int P=0)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = a * b;\n"
                "  assign t[3] = d;\n"
                "  for (genvar i = P; i < P + 1; i++) begin : L\n"
                "    assign y = t[i] ^ a;\n"
                "  end\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y_lb0, y_lb1, y_inv0, y_inv1, y_desc0, y_desc1, y_sh\n"
                ");\n"
                "  lb #(.N(1)) ul0(.a, .b, .y(y_lb0));\n"
                "  lb #(.N(3)) ul1(.a, .b, .y(y_lb1));\n"
                "  invb #(.N(4)) ui0(.a, .b, .y(y_inv0));\n"
                "  invb #(.N(6)) ui1(.a, .b, .y(y_inv1));\n"
                "  desc #(.N(2)) ud0(.a, .b, .y(y_desc0));\n"
                "  desc #(.N(4)) ud1(.a, .b, .y(y_desc1));\n"
                "  logic [31:0] w [4];\n"
                "  for (genvar g = 0; g < 4; g++) begin : G\n"
                "    shiftw #(.P(g)) us(.a, .b, .d, .y(w[g]));\n"
                "  end\n"
                "  assign y_sh = w[0] | w[1] | w[2] | w[3];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([bounds_sv], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y_lb0"]["comb_fo4"], 40.0, places=2)
            self.assertAlmostEqual(eps["top.y_inv0"]["comb_fo4"], 40.0, places=2)
            self.assertAlmostEqual(eps["top.y_desc1"]["comb_fo4"], 40.0, places=2)
            self.assertAlmostEqual(eps["top.y_sh"]["comb_fo4"], 23.6, places=2)

    def test_03_keep27c_package_aware_wildcard_shadowing(self):
        with tempfile.TemporaryDirectory(prefix="lde_r7_k27c_") as td:
            # Unrelated package wildcard import must NOT shadow module param N=4.
            unrelated = _write_file(
                os.path.join(td, "unrelated.sv"),
                "package cfg; parameter int DEPTH = 8; endpackage\n"
                "module top #(parameter int N=4)(\n"
                "  input logic [31:0] a, b,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  always_comb begin : q\n"
                "    import cfg::*;\n"
                "    y = a;\n"
                "    for (int i = 0; i < N; i++) y = y * b;\n"
                "  end\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([unrelated], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 40.0, places=2)

            # Colliding direct, transitive export p1::*, export *::*, and enum member MUST shadow.
            collide = _write_file(
                os.path.join(td, "collide.sv"),
                "package p_base;\n"
                "  localparam int K = 2;\n"
                "endpackage\n"
                "package p_exp_star;\n"
                "  import p_base::*;\n"
                "  export p_base::*;\n"
                "endpackage\n"
                "package p_exp_all;\n"
                "  import p_base::*;\n"
                "  export *::*;\n"
                "  localparam int UNUSED = K;\n"
                "endpackage\n"
                "package p_enum;\n"
                "  typedef enum int { E0 = 0, E1 = 1, E2 = 2 } e_t;\n"
                "endpackage\n"
                "package p_direct;\n"
                "  localparam int K = 2;\n"
                "endpackage\n"
                "module top #(parameter int K=1, parameter int E2=1)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y_dir, y_es, y_ea, y_en\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = a * b;\n"
                "  assign t[3] = d;\n"
                "  if (1) begin : GD\n"
                "    import p_direct::*;\n"
                "    assign y_dir = t[K] ^ a;\n"
                "  end\n"
                "  if (1) begin : GES\n"
                "    import p_exp_star::*;\n"
                "    assign y_es = t[K] ^ a;\n"
                "  end\n"
                "  if (1) begin : GEA\n"
                "    import p_exp_all::*;\n"
                "    assign y_ea = t[K] ^ a;\n"
                "  end\n"
                "  if (1) begin : GEN\n"
                "    import p_enum::*;\n"
                "    assign y_en = t[E2] ^ a;\n"
                "  end\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([collide], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            for ep in ("top.y_dir", "top.y_es", "top.y_ea", "top.y_en"):
                self.assertAlmostEqual(eps[ep]["comb_fo4"], 21.6, places=2, msg=ep)

            # Standalone unit test: unknown package wildcard fails closed to '*'.
            fo4_state.reset_global_state()
            node = {
                "kind": "PackageImportDeclaration",
                "items": [{
                    "kind": "PackageImportItem",
                    "package": {"kind": "Identifier", "text": "unknown_pkg"},
                    "item": {"kind": "Star", "text": "*"},
                }],
            }
            self.assertIn("*", ast_extract._collect_pkg_import_names(node))
            fo4_state._PKG_EXPORT_NAMES["known_pkg"] = frozenset({"ONLY_X"})
            node["items"][0]["package"]["text"] = "known_pkg"
            self.assertEqual(ast_extract._collect_pkg_import_names(node), {"ONLY_X"})

    def test_04_keep25_keep26_write_form_note46_and_aliasing(self):
        with tempfile.TemporaryDirectory(prefix="lde_r7_alias_") as td:
            # Generate-for divergent P write, agreed Q=2 read.
            w_gen = _write_file(
                os.path.join(td, "w_gen.sv"),
                "module ch #(parameter int P=1, parameter int Q=2)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  always_comb begin\n"
                "    t[0] = d; t[1] = d; t[2] = d; t[3] = d;\n"
                "    t[P] = a * b;\n"
                "  end\n"
                "  assign y = t[Q] ^ a;\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] w [4];\n"
                "  for (genvar g = 0; g < 4; g++) begin : G\n"
                "    ch #(.P(g)) u(.a, .b, .d, .y(w[g]));\n"
                "  end\n"
                "  assign y = w[0] | w[1] | w[2] | w[3];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([w_gen], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], 23.6, places=2)

            # Single-instance same-label conflict write-form.
            w_conf = _write_file(
                os.path.join(td, "w_conf.sv"),
                "module ch #(parameter int P=1, parameter int Q=2)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  logic [31:0] z;\n"
                "  if (P > 0) begin : g assign z = a; end\n"
                "  else begin : g assign z = b; end\n"
                "  always_comb begin\n"
                "    t[0] = d; t[1] = d; t[2] = d; t[3] = d;\n"
                "    t[P] = a * b;\n"
                "  end\n"
                "  assign y = t[Q] ^ z;\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic [31:0] y0);\n"
                "  ch #(.P(2)) u0(.a, .b, .d, .y(y0));\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([w_conf], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertAlmostEqual(_paths_by_ep(data)["top.y0"]["comb_fo4"], 21.6, places=2)

            # Sibling generate blocks write-form.
            w_sib = _write_file(
                os.path.join(td, "w_sib.sv"),
                "module ch #(parameter int P=1, parameter int Q=2)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  always_comb begin\n"
                "    t[0] = d; t[1] = d; t[2] = d; t[3] = d;\n"
                "    t[P] = a * b;\n"
                "  end\n"
                "  assign y = t[Q] ^ a;\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic [31:0] y0, y1);\n"
                "  if (1) begin : A ch #(.P(2)) u(.a, .b, .d, .y(y0)); end\n"
                "  if (1) begin : B ch #(.P(0)) u(.a, .b, .d, .y(y1)); end\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([w_sib], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            # KEEP-59: distinct generate blocks no longer collide, so B (P=0, Q=2) gets exact 1.6.
            self.assertAlmostEqual(eps["top.y0"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eps["top.y1"]["comb_fo4"], 1.6, places=2)

            # Loop defaults + port connection .x(t[Q]).
            w_port = _write_file(
                os.path.join(td, "w_port.sv"),
                "module leaf(input logic [31:0] x, output logic [31:0] y);\n"
                "  assign y = x ^ 32'h1;\n"
                "endmodule\n"
                "module ch #(parameter int P=1, parameter int Q=2)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  always_comb begin\n"
                "    for (int i = 0; i < 4; i++) t[i] = d;\n"
                "    t[P] = a * b;\n"
                "  end\n"
                "  leaf l(.x(t[Q]), .y(y));\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] w [4];\n"
                "  for (genvar g = 0; g < 4; g++) begin : G\n"
                "    ch #(.P(g)) u(.a, .b, .d, .y(w[g]));\n"
                "  end\n"
                "  assign y = w[0] | w[1] | w[2] | w[3];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([w_port], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], 23.6, places=2)

            # NOTE-46 literal read t[0], reverse sym read t[P] with literal deep write t[Q],
            # whole-array default '{default: d}, and positive control literal-only agreed Q=2.
            n46_variants = _write_file(
                os.path.join(td, "n46_variants.sv"),
                "module lit_r #(parameter int P=1)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  always_comb begin\n"
                "    t[0] = d; t[1] = d; t[2] = d; t[3] = d;\n"
                "    t[P] = a * b;\n"
                "  end\n"
                "  assign y = t[0] ^ a;\n"
                "endmodule\n"
                "module rev_rw #(parameter int P=1, parameter int Q=2)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  always_comb begin\n"
                "    t[0] = d; t[1] = d; t[2] = d; t[3] = d;\n"
                "    t[P] = d;\n"
                "    t[Q] = a * b;\n"
                "  end\n"
                "  assign y = t[P] ^ a;\n"
                "endmodule\n"
                "module arr_def #(parameter int P=1, parameter int Q=2)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  always_comb begin\n"
                "    t = '{default: d};\n"
                "    t[P] = a * b;\n"
                "  end\n"
                "  assign y = t[Q] ^ a;\n"
                "endmodule\n"
                "module lit_only #(parameter int P=1, parameter int Q=2)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] s [4];\n"
                "  assign s[0] = a * b;\n"
                "  assign s[1] = d;\n"
                "  assign s[2] = d + 32'd5;\n"
                "  assign s[3] = d;\n"
                "  assign y = s[Q] ^ a;\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y_n46, y_rev, y_def, y_pos\n"
                ");\n"
                "  logic [31:0] w1 [4], w2 [4], w3 [4], w4 [4];\n"
                "  for (genvar g = 0; g < 4; g++) begin : G\n"
                "    lit_r #(.P(g)) u1(.a, .b, .d, .y(w1[g]));\n"
                "    rev_rw #(.P(g)) u2(.a, .b, .d, .y(w2[g]));\n"
                "    arr_def #(.P(g)) u3(.a, .b, .d, .y(w3[g]));\n"
                "    lit_only #(.P(g)) u4(.a, .b, .d, .y(w4[g]));\n"
                "  end\n"
                "  assign y_n46 = w1[0] | w1[1] | w1[2] | w1[3];\n"
                "  assign y_rev = w2[0] | w2[1] | w2[2] | w2[3];\n"
                "  assign y_def = w3[0] | w3[1] | w3[2] | w3[3];\n"
                "  assign y_pos = w4[0] | w4[1] | w4[2] | w4[3];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([n46_variants], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y_n46"]["comb_fo4"], 23.6, places=2)
            self.assertAlmostEqual(eps["top.y_rev"]["comb_fo4"], 23.6, places=2)
            self.assertAlmostEqual(eps["top.y_def"]["comb_fo4"], 23.6, places=2)
            self.assertAlmostEqual(eps["top.y_pos"]["comb_fo4"], 13.6, places=2)

            # 2-D and struct-field aliasing vs proven disjointness.
            disjoint = _write_file(
                os.path.join(td, "disjoint.sv"),
                "typedef struct packed { logic [31:0] f; logic [31:0] g; } s_t;\n"
                "module sub #(parameter int P=0)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y_md_dis, y_md_ali, y_sf_dis, y_sf_ali\n"
                ");\n"
                "  logic [31:0] m1 [4][4];\n"
                "  logic [31:0] m2 [4][4];\n"
                "  s_t s1 [4];\n"
                "  s_t s2 [4];\n"
                "  always_comb begin\n"
                "    m1[2][0] = d; m1[1][P] = a * b;\n"
                "    m2[2][0] = d; m2[2][P] = a * b;\n"
                "    s1[2].f = d; s1[P].g = a * b;\n"
                "    s2[2].f = d; s2[P].f = a * b;\n"
                "  end\n"
                "  assign y_md_dis = m1[2][0] ^ a;\n"
                "  assign y_md_ali = m2[2][0] ^ a;\n"
                "  assign y_sf_dis = s1[2].f ^ a;\n"
                "  assign y_sf_ali = s2[2].f ^ a;\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y_md_dis, y_md_ali, y_sf_dis, y_sf_ali\n"
                ");\n"
                "  logic [31:0] w1 [2], w2 [2], w3 [2], w4 [2];\n"
                "  for (genvar g = 0; g < 2; g++) begin : G\n"
                "    sub #(.P(g)) u(.a, .b, .d, .y_md_dis(w1[g]), .y_md_ali(w2[g]),\n"
                "                   .y_sf_dis(w3[g]), .y_sf_ali(w4[g]));\n"
                "  end\n"
                "  assign y_md_dis = w1[0];\n"
                "  assign y_md_ali = w2[0];\n"
                "  assign y_sf_dis = w3[0];\n"
                "  assign y_sf_ali = w4[0];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([disjoint], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y_md_dis"]["comb_fo4"], 1.6, places=2)
            self.assertAlmostEqual(eps["top.y_md_ali"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eps["top.y_sf_dis"]["comb_fo4"], 1.6, places=2)
            self.assertAlmostEqual(eps["top.y_sf_ali"]["comb_fo4"], 21.6, places=2)

            # Dependent module/gen-block localparam writes, shadowed local / const block localparam
            # inside a divergent-P module, whole-array default rev_rw (Site C norm_name),
            # output-port stripped-param write, and case-statement stripped-param write.
            scoped_sv = _write_file(
                os.path.join(td, "scoped_param_sym.sv"),
                "module mul_leaf(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  assign y = a * b;\n"
                "endmodule\n"
                "module dep_mod_lp #(parameter int P=1, parameter int Q=2)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y\n"
                ");\n"
                "  localparam int L = P + 1;\n"
                "  logic [31:0] t [4];\n"
                "  always_comb begin\n"
                "    t[0] = d; t[1] = d; t[2] = d; t[3] = d;\n"
                "    t[L] = a * b;\n"
                "  end\n"
                "  assign y = t[Q] ^ a;\n"
                "endmodule\n"
                "module dep_gen_lp #(parameter int P=1, parameter int Q=2)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = d;\n"
                "  assign t[3] = d;\n"
                "  if (1) begin : GB\n"
                "    localparam int L = P;\n"
                "    assign t[L] = a * b;\n"
                "  end\n"
                "  assign y = t[Q] ^ a;\n"
                "endmodule\n"
                "module sh_local_p #(parameter int P=1)(\n"
                "  input logic [3:0] en, input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y3\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  always_comb begin\n"
                "    t[0] = d; t[1] = d; t[2] = d; t[3] = d;\n"
                "    for (int i = 0; i < 1; i++) begin\n"
                "      if (en[i]) begin\n"
                "        int P = 1;\n"
                "        t[P] = a * b;\n"
                "      end\n"
                "    end\n"
                "    y3 = t[3];\n"
                "  end\n"
                "endmodule\n"
                "module sh_const_gb_p #(parameter int P=1)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y3\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = d;\n"
                "  assign t[3] = d;\n"
                "  if (1) begin : GCONST\n"
                "    localparam int P = 1;\n"
                "    assign t[P] = a * b;\n"
                "  end\n"
                "  assign y3 = t[3];\n"
                "endmodule\n"
                "module def_rev_rw #(parameter int P=1, parameter int Q=2)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  always_comb begin\n"
                "    t = '{default: d};\n"
                "    t[Q] = a * b;\n"
                "  end\n"
                "  assign y = t[P] ^ a;\n"
                "endmodule\n"
                "module out_port_w #(parameter int P=1, parameter int Q=2)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = d;\n"
                "  assign t[3] = d;\n"
                "  mul_leaf l(.a, .b, .y(t[P]));\n"
                "  assign y = t[Q] ^ a;\n"
                "endmodule\n"
                "module case_w #(parameter int P=1, parameter int Q=2)(\n"
                "  input logic sel, input logic [31:0] a, b, d, output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  always_comb begin\n"
                "    t[0] = d; t[1] = d; t[2] = d; t[3] = d;\n"
                "    case (sel)\n"
                "      1'b0: t[P] = a * b;\n"
                "      default: t[0] = d;\n"
                "    endcase\n"
                "  end\n"
                "  assign y = t[Q] ^ a;\n"
                "endmodule\n"
                "module top(\n"
                "  input logic sel, input logic [3:0] en, input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y_mlp, y_glp, y_shp, y_gbp, y_drev, y_outp, y_case\n"
                ");\n"
                "  logic [31:0] wm [2], wg [2], ws [2], wc [2], wr [2], wo [2], wk [2];\n"
                "  for (genvar g = 0; g < 2; g++) begin : G\n"
                "    dep_mod_lp #(.P(g)) um(.a, .b, .d, .y(wm[g]));\n"
                "    dep_gen_lp #(.P(g)) ug(.a, .b, .d, .y(wg[g]));\n"
                "    sh_local_p #(.P(g)) us(.en, .a, .b, .d, .y3(ws[g]));\n"
                "    sh_const_gb_p #(.P(g)) uc(.a, .b, .d, .y3(wc[g]));\n"
                "    def_rev_rw #(.P(g)) ur(.a, .b, .d, .y(wr[g]));\n"
                "    out_port_w #(.P(g)) uo(.a, .b, .d, .y(wo[g]));\n"
                "    case_w #(.P(g)) uk(.sel, .a, .b, .d, .y(wk[g]));\n"
                "  end\n"
                "  assign y_mlp = wm[0] | wm[1];\n"
                "  assign y_glp = wg[0] | wg[1];\n"
                "  assign y_shp = ws[0] | ws[1];\n"
                "  assign y_gbp = wc[0] | wc[1];\n"
                "  assign y_drev = wr[0] | wr[1];\n"
                "  assign y_outp = wo[0] | wo[1];\n"
                "  assign y_case = wk[0] | wk[1];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([scoped_sv], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y_mlp"]["comb_fo4"], 22.6, places=2)
            self.assertAlmostEqual(eps["top.y_glp"]["comb_fo4"], 22.6, places=2)
            self.assertAlmostEqual(eps["top.y_shp"]["comb_fo4"], 1.0, places=2)
            self.assertFalse(any("Mul" in s.get("operator", "") for s in eps["top.y_shp"]["stages"]))
            self.assertAlmostEqual(eps["top.y_gbp"]["comb_fo4"], 1.0, places=2)
            self.assertFalse(any("Mul" in s.get("operator", "") for s in eps["top.y_gbp"]["stages"]))
            self.assertAlmostEqual(eps["top.y_drev"]["comb_fo4"], 22.6, places=2)
            self.assertAlmostEqual(eps["top.y_outp"]["comb_fo4"], 22.6, places=2)
            self.assertAlmostEqual(eps["top.y_case"]["comb_fo4"], 22.6, places=2)

    def test_05_bug3b_cycles_mixed_bucket_determinism_and_cache_invalidation(self):
        with tempfile.TemporaryDirectory(prefix="lde_r7_det_") as td:
            # All-literal cyclic array must terminate cleanly via LoopBreak with memo=0 == 1.
            cyc = _write_file(
                os.path.join(td, "cyc.sv"),
                "module ch #(parameter int P=0)(\n"
                "  input logic [31:0] d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] c [2];\n"
                "  assign c[0] = c[1] ^ d;\n"
                "  assign c[1] = c[0] ^ d;\n"
                "  assign y = c[P];\n"
                "endmodule\n"
                "module top(input logic [31:0] d, output logic [31:0] y);\n"
                "  logic [31:0] w [2];\n"
                "  for (genvar g = 0; g < 2; g++) begin : G\n"
                "    ch #(.P(g)) u(.d, .y(w[g]));\n"
                "  end\n"
                "  assign y = w[0] | w[1];\n"
                "endmodule\n",
            )
            p_m0, d_m0 = _run_lde_json([cyc], "top", env_extra={"LDE_O1_MEMO": "0"})
            p_m1, d_m1 = _run_lde_json([cyc], "top", env_extra={"LDE_O1_MEMO": "1"})
            self.assertEqual(p_m0.returncode, 0, p_m0.stderr)
            self.assertEqual(p_m1.returncode, 0, p_m1.stderr)
            self.assertEqual(
                json.dumps(d_m0["paths"], sort_keys=True),
                json.dumps(d_m1["paths"], sort_keys=True),
            )

            # Mixed symbolic+literal pend_cnt_nx-style bucket keeps sibling self-loop blocking.
            mixed = _write_file(
                os.path.join(td, "mixed.sv"),
                "module ch #(parameter int P=0)(\n"
                "  input logic clk,\n"
                "  input logic [3:0] a, b,\n"
                "  output logic [3:0] y\n"
                ");\n"
                "  logic [3:0] pend_cnt_nx [2];\n"
                "  logic [3:0] pend_cnt_q [2];\n"
                "  always_comb begin\n"
                "    pend_cnt_nx[0] = pend_cnt_q[0] + a;\n"
                "    pend_cnt_nx[1] = pend_cnt_q[1] + b;\n"
                "    pend_cnt_nx[P] = pend_cnt_q[P] + 4'd1;\n"
                "  end\n"
                "  always_ff @(posedge clk) begin\n"
                "    pend_cnt_q[0] <= pend_cnt_nx[0];\n"
                "    pend_cnt_q[1] <= pend_cnt_nx[1];\n"
                "  end\n"
                "  assign y = pend_cnt_nx[P];\n"
                "endmodule\n"
                "module top(input logic clk, input logic [3:0] a, b, output logic [3:0] y);\n"
                "  logic [3:0] w [2];\n"
                "  for (genvar g = 0; g < 2; g++) begin : G\n"
                "    ch #(.P(g)) u(.clk, .a, .b, .y(w[g]));\n"
                "  end\n"
                "  assign y = w[0] | w[1];\n"
                "endmodule\n",
            )
            pm, dm = _run_lde_json([mixed], "top")
            self.assertEqual(pm.returncode, 0, pm.stderr)
            eps_m = _paths_by_ep(dm)
            self.assertLessEqual(eps_m["top.y"]["comb_fo4"], 10.0)

            # Determinism (workers 1 vs 2, PYTHONHASHSEED 0 vs 1) + Tier-1 & Tier-3 cache parity
            # when editing ONLY t[P] in place from d to a * b.
            cache_sv = _write_file(
                os.path.join(td, "cache_edit.sv"),
                "module ch #(parameter int P=1, parameter int Q=2)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  always_comb begin\n"
                "    t[0] = d; t[1] = d; t[2] = d; t[3] = d;\n"
                "    t[P] = d;\n"
                "  end\n"
                "  assign y = t[Q] ^ a;\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] w [4];\n"
                "  for (genvar g = 0; g < 4; g++) begin : G\n"
                "    ch #(.P(g)) u(.a, .b, .d, .y(w[g]));\n"
                "  end\n"
                "  assign y = w[0] | w[1] | w[2] | w[3];\n"
                "endmodule\n",
            )
            cache_path = os.path.join(td, "lde.cache")
            pc1, dc1 = _run_lde_json([cache_sv], "top", extra_args=["--cache", cache_path])
            pc_warm, dc_warm = _run_lde_json([cache_sv], "top", extra_args=["--cache", cache_path])
            self.assertEqual(pc1.returncode, 0, pc1.stderr)
            self.assertEqual(pc_warm.returncode, 0, pc_warm.stderr)
            self.assertAlmostEqual(_paths_by_ep(dc1)["top.y"]["comb_fo4"], 3.6, places=2)
            self.assertEqual(
                json.dumps(dc1["paths"], sort_keys=True),
                json.dumps(dc_warm["paths"], sort_keys=True),
            )

            # Edit ONLY t[P] = d -> t[P] = a * b (touching neither t[2] nor y).
            with open(cache_sv, "r", encoding="utf-8") as fh:
                old_sv = fh.read()
            new_sv = old_sv.replace("    t[P] = d;\n", "    t[P] = a * b;\n")
            self.assertNotEqual(old_sv, new_sv)
            _write_file(cache_sv, new_sv)
            pt3, dt3 = _run_lde_json([cache_sv], "top", extra_args=["--cache", cache_path])
            pcold, dcold = _run_lde_json([cache_sv], "top")
            self.assertEqual(pt3.returncode, 0, pt3.stderr)
            self.assertEqual(pcold.returncode, 0, pcold.stderr)
            self.assertAlmostEqual(_paths_by_ep(dt3)["top.y"]["comb_fo4"], 23.6, places=2)
            self.assertEqual(
                json.dumps(dt3["paths"], sort_keys=True),
                json.dumps(dcold["paths"], sort_keys=True),
            )

            # --workers 1 == 2, LDE_O1_MEMO=0 == 1, PYTHONHASHSEED=0 == 1.
            pw1, dw1 = _run_lde_json([cache_sv], "top", extra_args=["--workers", "1"])
            pw2, dw2 = _run_lde_json([cache_sv], "top", extra_args=["--workers", "2"])
            pm0, dm0 = _run_lde_json([cache_sv], "top", env_extra={"LDE_O1_MEMO": "0"})
            ph0, dh0 = _run_lde_json([cache_sv], "top", env_extra={"PYTHONHASHSEED": "0"})
            ph1, dh1 = _run_lde_json([cache_sv], "top", env_extra={"PYTHONHASHSEED": "1"})
            for p_res in (pw1, pw2, pm0, ph0, ph1):
                self.assertEqual(p_res.returncode, 0, p_res.stderr)
            ref = json.dumps(dw1["paths"], sort_keys=True)
            self.assertEqual(ref, json.dumps(dw2["paths"], sort_keys=True))
            self.assertEqual(ref, json.dumps(dm0["paths"], sort_keys=True))
            self.assertEqual(ref, json.dumps(dh0["paths"], sort_keys=True))
            self.assertEqual(ref, json.dumps(dh1["paths"], sort_keys=True))

            # Reverse-direction Tier-3 cache invalidation: edit ONLY t[2] = d -> t[2] = a * b
            # when y reads symbolic stripped-param t[P].
            rev_sv = _write_file(
                os.path.join(td, "cache_rev_edit.sv"),
                "module rev_rw #(parameter int P=1, parameter int Q=2)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  always_comb begin\n"
                "    t[0] = d; t[1] = d; t[2] = d; t[3] = d;\n"
                "    t[P] = d;\n"
                "  end\n"
                "  assign y = t[P] ^ a;\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] w [4];\n"
                "  for (genvar g = 0; g < 4; g++) begin : G\n"
                "    rev_rw #(.P(g)) u(.a, .b, .d, .y(w[g]));\n"
                "  end\n"
                "  assign y = w[0] | w[1] | w[2] | w[3];\n"
                "endmodule\n",
            )
            rev_cache = os.path.join(td, "lde_rev.cache")
            pr1, dr1 = _run_lde_json([rev_sv], "top", extra_args=["--cache", rev_cache])
            self.assertEqual(pr1.returncode, 0, pr1.stderr)
            self.assertAlmostEqual(_paths_by_ep(dr1)["top.y"]["comb_fo4"], 3.6, places=2)
            with open(rev_sv, "r", encoding="utf-8") as fh:
                old_rsv = fh.read()
            new_rsv = old_rsv.replace("t[2] = d;", "t[2] = a * b;")
            self.assertNotEqual(old_rsv, new_rsv)
            _write_file(rev_sv, new_rsv)
            pr_t3, dr_t3 = _run_lde_json([rev_sv], "top", extra_args=["--cache", rev_cache])
            pr_cold, dr_cold = _run_lde_json([rev_sv], "top")
            self.assertEqual(pr_t3.returncode, 0, pr_t3.stderr)
            self.assertEqual(pr_cold.returncode, 0, pr_cold.stderr)
            self.assertAlmostEqual(_paths_by_ep(dr_t3)["top.y"]["comb_fo4"], 23.6, places=2)
            self.assertEqual(
                json.dumps(dr_t3["paths"], sort_keys=True),
                json.dumps(dr_cold["paths"], sort_keys=True),
            )

    def test_06_verifier_r1_keep_r7_1_keep_r7_2_and_note_r7_1(self):
        # NOTE-R7-1: transient / id()-keyed state must never be shard-capturable.
        capturable = set(fo4_state._shard_capturable())
        self.assertNotIn("_PARAM_SYM_OUT", capturable)
        self.assertNotIn("_SIGMAP_PARAM_SYM", capturable)

        with tempfile.TemporaryDirectory(prefix="lde_r7_vr1_") as td:
            # KEEP-R7-1: nested GenerateBlock / LoopGenerate shadowing outer const localparam
            # with inner divergent localparam (both write, Site-C read, w31 acting, and negative).
            k_r7_1 = _write_file(
                os.path.join(td, "keep_r7_1.sv"),
                "module h1_write #(parameter int P=1, parameter int Q=2)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d; assign t[1] = d; assign t[2] = d; assign t[3] = d;\n"
                "  if (1) begin : OUTER\n"
                "    localparam int X = 1;\n"
                "    if (1) begin : INNER\n"
                "      localparam int X = P;\n"
                "      assign t[X] = a * b;\n"
                "    end\n"
                "  end\n"
                "  assign y = t[Q] ^ a;\n"
                "endmodule\n"
                "module h1_sitec #(parameter int P=1, parameter int Q=2)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  always_comb begin\n"
                "    t = '{default: d};\n"
                "    t[Q] = a * b;\n"
                "  end\n"
                "  if (1) begin : OUTER\n"
                "    localparam int X = 1;\n"
                "    if (1) begin : INNER\n"
                "      localparam int X = P;\n"
                "      assign y = t[X] ^ a;\n"
                "    end\n"
                "  end\n"
                "endmodule\n"
                "module h1_shadow_p #(parameter int P=1, parameter int Q=2)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y\n"
                ");\n"
                "  localparam int L = P;\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d; assign t[1] = d; assign t[2] = d; assign t[3] = d;\n"
                "  if (1) begin : OUTER\n"
                "    localparam int P = 1;\n"
                "    for (genvar i = 0; i < 1; i++) begin : GL\n"
                "      localparam int P = L + i;\n"
                "      assign t[P] = a * b;\n"
                "    end\n"
                "  end\n"
                "  assign y = t[Q] ^ a;\n"
                "endmodule\n"
                "module h1_const_neg #(parameter int P=1)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d; assign t[1] = d; assign t[2] = d; assign t[3] = d;\n"
                "  if (1) begin : OUTER\n"
                "    localparam int X = 1;\n"
                "    if (1) begin : INNER\n"
                "      localparam int Y = X + 1;\n"
                "      assign t[Y] = a * b;\n"
                "    end\n"
                "  end\n"
                "  assign y = t[3];\n"
                "endmodule\n"
                "module h1_w31_act #(parameter int P=1, parameter int Q=2)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  logic [31:0] s [2];\n"
                "  assign t[0] = d; assign t[1] = d; assign t[2] = d; assign t[3] = d;\n"
                "  if (1) begin : OUTER\n"
                "    localparam int X = 1;\n"
                "    if (1) begin : INNER\n"
                "      localparam int N = 2;\n"
                "      localparam int X = P;\n"
                "      for (genvar i = 0; i < N; i++) begin : AL\n"
                "        assign s[i] = d;\n"
                "      end\n"
                "      assign t[X] = a * b;\n"
                "    end\n"
                "  end\n"
                "  assign y = t[Q] ^ a;\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y_wr, y_sc, y_shp, y_neg, y_w31\n"
                ");\n"
                "  logic [31:0] w1 [2], w2 [2], w3 [2], w4 [2], w5 [2];\n"
                "  for (genvar g = 0; g < 2; g++) begin : G\n"
                "    h1_write #(.P(g)) u1(.a, .b, .d, .y(w1[g]));\n"
                "    h1_sitec #(.P(g)) u2(.a, .b, .d, .y(w2[g]));\n"
                "    h1_shadow_p #(.P(g)) u3(.a, .b, .d, .y(w3[g]));\n"
                "    h1_const_neg #(.P(g)) u4(.a, .b, .d, .y(w4[g]));\n"
                "    h1_w31_act #(.P(g)) u5(.a, .b, .d, .y(w5[g]));\n"
                "  end\n"
                "  assign y_wr = w1[0] | w1[1];\n"
                "  assign y_sc = w2[0] | w2[1];\n"
                "  assign y_shp = w3[0] | w3[1];\n"
                "  assign y_neg = w4[0] | w4[1];\n"
                "  assign y_w31 = w5[0] | w5[1];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([k_r7_1], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            for ep in ("top.y_wr", "top.y_sc", "top.y_shp", "top.y_w31"):
                self.assertAlmostEqual(eps[ep]["comb_fo4"], 22.6, places=2, msg=ep)
            self.assertAlmostEqual(eps["top.y_neg"]["comb_fo4"], 1.0, places=2)
            self.assertFalse(any("Mul" in s.get("operator", "") for s in eps["top.y_neg"]["stages"]))

            # KEEP-R7-2: port connections using gen-block-local dependent localparam L = P.
            k_r7_2 = _write_file(
                os.path.join(td, "keep_r7_2.sv"),
                "module mul_leaf(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  assign y = a * b;\n"
                "endmodule\n"
                "module id_leaf(input logic [31:0] x, output logic [31:0] y);\n"
                "  assign y = x;\n"
                "endmodule\n"
                "module h2_outp #(parameter int P=1, parameter int Q=2)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d; assign t[1] = d; assign t[2] = d; assign t[3] = d;\n"
                "  if (1) begin : GB\n"
                "    localparam int L = P;\n"
                "    mul_leaf l(.a, .b, .y(t[L]));\n"
                "  end\n"
                "  assign y = t[Q] ^ a;\n"
                "endmodule\n"
                "module h2_both #(parameter int P=1)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d; assign t[1] = d; assign t[2] = a * b; assign t[3] = d;\n"
                "  if (1) begin : GB\n"
                "    localparam int L = P;\n"
                "    id_leaf dw(.x(d), .y(t[L]));\n"
                "    id_leaf dr(.x(t[L]), .y(y));\n"
                "  end\n"
                "endmodule\n"
                "module h2_const_neg #(parameter int P=1)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d; assign t[1] = d; assign t[2] = d; assign t[3] = d;\n"
                "  if (1) begin : GCONST\n"
                "    localparam int P = 1;\n"
                "    mul_leaf l(.a, .b, .y(t[P]));\n"
                "  end\n"
                "  assign y = t[3];\n"
                "endmodule\n"
                "module h2_loop_port #(parameter int P=1, parameter int Q=2)(\n"
                "  input logic [31:0] a, b, d, output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d; assign t[1] = d; assign t[2] = d; assign t[3] = d;\n"
                "  for (genvar i = 0; i < 1; i++) begin : GL\n"
                "    localparam int L = P + i;\n"
                "    mul_leaf l(.a, .b, .y(t[L]));\n"
                "  end\n"
                "  assign y = t[Q] ^ a;\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y_outp, y_both, y_neg, y_lport\n"
                ");\n"
                "  logic [31:0] w1 [2], w2 [2], w3 [2], w4 [2];\n"
                "  for (genvar g = 0; g < 2; g++) begin : G\n"
                "    h2_outp #(.P(g)) u1(.a, .b, .d, .y(w1[g]));\n"
                "    h2_both #(.P(g)) u2(.a, .b, .d, .y(w2[g]));\n"
                "    h2_const_neg #(.P(g)) u3(.a, .b, .d, .y(w3[g]));\n"
                "    h2_loop_port #(.P(g)) u4(.a, .b, .d, .y(w4[g]));\n"
                "  end\n"
                "  assign y_outp = w1[0] | w1[1];\n"
                "  assign y_both = w2[0] | w2[1];\n"
                "  assign y_neg = w3[0] | w3[1];\n"
                "  assign y_lport = w4[0] | w4[1];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([k_r7_2], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y_outp"]["comb_fo4"], 22.6, places=2)
            self.assertAlmostEqual(eps["top.y_both"]["comb_fo4"], 21.0, places=2)
            self.assertAlmostEqual(eps["top.y_neg"]["comb_fo4"], 1.0, places=2)
            self.assertFalse(any("Mul" in s.get("operator", "") for s in eps["top.y_neg"]["stages"]))
            self.assertAlmostEqual(eps["top.y_lport"]["comb_fo4"], 22.6, places=2)


if __name__ == "__main__":
    unittest.main()
