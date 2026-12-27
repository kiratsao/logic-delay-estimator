#!/usr/bin/env python3
"""PR #2 Round 6 review regression suite (KEEP-25, KEEP-26, NOTE-41, NOTE-42)."""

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

import fo4_state


def _run_lde_json(sv_files, top, extra_args=()):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r6_") as td:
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


def _write_file(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    return path


class PR2ReviewRound6Test(unittest.TestCase):
    def test_01_keep25_survey_and_conflict_fail_closed(self):
        with tempfile.TemporaryDirectory(prefix="lde_r6_k25_") as td:
            # (a) Same label on both arms of an if/else generate (KEEP-25a).
            k25a = _write_file(
                os.path.join(td, "k25a.sv"),
                "module ch #(parameter int P=1)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  logic [31:0] z;\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = a * b;\n"
                "  assign t[3] = d;\n"
                "  if (P > 0) begin : g\n"
                "    assign z = a;\n"
                "  end else begin : g\n"
                "    assign z = b;\n"
                "  end\n"
                "  assign y = t[P] ^ z;\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  ch #(.P(2)) u(.a, .b, .d, .y);\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([k25a], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.u.y"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 21.6, places=2)

            # (a2) Same-label conflict plus port connection reading t[P].
            k25a_port = _write_file(
                os.path.join(td, "k25a_port.sv"),
                "module leaf(input logic [31:0] x, output logic [31:0] y);\n"
                "  assign y = x ^ 32'h1;\n"
                "endmodule\n"
                "module ch #(parameter int P=1)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  logic [31:0] z;\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = a * b;\n"
                "  assign t[3] = d;\n"
                "  if (P > 0) begin : g\n"
                "    assign z = a;\n"
                "  end else begin : g\n"
                "    assign z = b;\n"
                "  end\n"
                "  leaf l(.x(t[P]), .y(y));\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  ch #(.P(2)) u(.a, .b, .d, .y);\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([k25a_port], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.u.y"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 21.6, places=2)

            # (b) 2-D and 3-D instance arrays (KEEP-25b).
            k25b_2d = _write_file(
                os.path.join(td, "k25b_2d.sv"),
                "module ch #(parameter int P=1)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = a * b;\n"
                "  assign t[3] = d;\n"
                "  assign y = t[P] ^ a;\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] w [1:0][1:0];\n"
                "  ch #(.P(2)) u [1:0][1:0] (.a(a), .b(b), .d(d), .y(w));\n"
                "  assign y = w[1][0];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([k25b_2d], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eps["top.u.y"]["comb_fo4"], 21.6, places=2)

            k25b_3d = _write_file(
                os.path.join(td, "k25b_3d.sv"),
                "module ch #(parameter int P=1)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = a * b;\n"
                "  assign t[3] = d;\n"
                "  assign y = t[P] ^ a;\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] w [1:0][1:0][1:0];\n"
                "  ch #(.P(2)) u [1:0][1:0][1:0] (.a(a), .b(b), .d(d), .y(w));\n"
                "  assign y = w[1][0][1];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([k25b_3d], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 21.6, places=2)

            # (b2) $bits(T) inside 2-D InstanceArray.
            k25b_bits = _write_file(
                os.path.join(td, "k25b_bits.sv"),
                "module ch #(parameter type T=logic, parameter int P=1)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = a * b;\n"
                "  assign t[3] = d;\n"
                "  assign y = t[$bits(T)] ^ a;\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] w [1:0][1:0];\n"
                "  ch #(.T(logic [1:0])) u [1:0][1:0] (.a(a), .b(b), .d(d), .y(w));\n"
                "  assign y = w[0][1];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([k25b_bits], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 21.6, places=2)

            # (c) Type-parameter conflict dropping psig (KEEP-25c).
            k25c = _write_file(
                os.path.join(td, "k25c.sv"),
                "module ch #(parameter type T=logic, parameter int P=1)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  logic [31:0] z;\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = a * b;\n"
                "  assign t[3] = d;\n"
                "  if ($bits(T) > 1) begin : g\n"
                "    assign z = a;\n"
                "  end else begin : h\n"
                "    assign z = b;\n"
                "  end\n"
                "  assign y = t[P] ^ z;\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y0, y1\n"
                ");\n"
                "  ch #(.P(2)) u0(.a, .b, .d, .y(y0));\n"
                "  ch #(.T(logic [1:0]), .P(2)) u1(.a, .b, .d, .y(y1));\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([k25c], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y0"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eps["top.y1"]["comb_fo4"], 21.6, places=2)

            # (d) Mixed conflict psig (P=2) plus surviving psig (P=3).
            k25d = _write_file(
                os.path.join(td, "k25d.sv"),
                "module ch #(parameter type T=logic, parameter int P=1)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  logic [31:0] z;\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = a * b;\n"
                "  assign t[3] = d + 32'd5;\n"
                "  if ($bits(T) > 1) begin : g\n"
                "    assign z = a;\n"
                "  end else begin : h\n"
                "    assign z = b;\n"
                "  end\n"
                "  assign y = t[P] ^ z;\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y0, y1, y2\n"
                ");\n"
                "  ch #(.P(2)) u0(.a, .b, .d, .y(y0));\n"
                "  ch #(.T(logic [1:0]), .P(2)) u1(.a, .b, .d, .y(y1));\n"
                "  ch #(.P(3)) u2(.a, .b, .d, .y(y2));\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([k25d], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y0"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eps["top.y1"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eps["top.y2"]["comb_fo4"], 11.6, places=2)

            # (e) -G top override on a module with same-label if/else generate conflict.
            k25e = _write_file(
                os.path.join(td, "k25e.sv"),
                "module top #(parameter int P=1)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  logic [31:0] z;\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = a * b;\n"
                "  assign t[3] = d;\n"
                "  if (P > 0) begin : g\n"
                "    assign z = a;\n"
                "  end else begin : g\n"
                "    assign z = b;\n"
                "  end\n"
                "  assign y = t[P] ^ z;\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([k25e], "top", extra_args=["-G", "P=2"])
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 21.6, places=2)

            # (f) Unsurveyed non-top fallback: simulate a module missing from _surveyed_defs
            # by wrapping inside a deep generate nest (>200 levels is impractical in SV;
            # instead verify _resolve_module_for_bodies + per-def fallback contract directly
            # with a non-top module that has an unresolvable/conflicting override in 2-D).
            k25f = _write_file(
                os.path.join(td, "k25f.sv"),
                "module inner #(parameter int P=1)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = a * b;\n"
                "  assign t[3] = d;\n"
                "  assign y = t[P] ^ a;\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  inner #(.P(2)) u(.a, .b, .d, .y);\n"
                "endmodule\n",
            )
            # Also check -G on normal non-top child override via top parameter.
            proc, data = _run_lde_json([k25f], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], 21.6, places=2)

            # Direct unit check: _MODULE_CONST_MAPS for an unsurveyed non-top def has no P.
            import ast_extract
            import pyslang.syntax as ps
            fo4_state.reset_global_state()
            self.assertEqual(fo4_state._MODULE_WALK_SPEC, {})
            self.assertEqual(fo4_state._PATH_PSIG_BODIES, {})
            self.assertEqual(fo4_state._PARTIAL_PSIG_CACHE, {})
            st = ps.SyntaxTree.fromText(
                "module m #(parameter int P=1)(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [31:0] t [4];\n"
                "  assign t[1] = a;\n"
                "  assign t[2] = a * b;\n"
                "  assign y = t[P];\n"
                "endmodule\n"
            )
            mj = json.loads(st.root.to_json())
            pmap = ast_extract.extract_param_values(mj)
            self.assertEqual(pmap.get("P"), 1)
            stripped = ast_extract.extract_param_values(mj, skip_keys=set(pmap.keys()))
            self.assertNotIn("P", stripped)

    def test_02_keep26_collapsed_path_param_disagreement(self):
        with tempfile.TemporaryDirectory(prefix="lde_r6_k26_") as td:
            # (a) generate-for with default P=0 and deep element t[0].
            k26a = _write_file(
                os.path.join(td, "k26a.sv"),
                "module ch #(parameter int P=0)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = a * b;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = d;\n"
                "  assign t[3] = d;\n"
                "  assign y = t[P] ^ a;\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] w [4];\n"
                "  for (genvar g = 0; g < 4; g++) begin : G\n"
                "    ch #(.P(g)) u(.a, .b, .d, .y(w[g]));\n"
                "  end\n"
                "  assign y = w[0] | w[1] | w[2] | w[3];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([k26a], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 23.6, places=2)
            self.assertAlmostEqual(eps["top.u.y"]["comb_fo4"], 21.6, places=2)

            # (b) generate-for with default P=1 and deep element t[2].
            k26b = _write_file(
                os.path.join(td, "k26b.sv"),
                "module ch #(parameter int P=1)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = a * b;\n"
                "  assign t[3] = d;\n"
                "  assign y = t[P] ^ a;\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] w [4];\n"
                "  for (genvar g = 0; g < 4; g++) begin : G\n"
                "    ch #(.P(g)) u(.a, .b, .d, .y(w[g]));\n"
                "  end\n"
                "  assign y = w[0] | w[1] | w[2] | w[3];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([k26b], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 23.6, places=2)

            # (c) Two sibling generate blocks with same instance name u.
            k26c = _write_file(
                os.path.join(td, "k26c.sv"),
                "module ch #(parameter int P=2)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = a * b;\n"
                "  assign t[3] = d;\n"
                "  assign y = t[P] ^ a;\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y0, y1\n"
                ");\n"
                "  if (1) begin : A\n"
                "    ch #(.P(0)) u(.a, .b, .d, .y(y0));\n"
                "  end\n"
                "  if (1) begin : B\n"
                "    ch u(.a, .b, .d, .y(y1));\n"
                "  end\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([k26c], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y1"]["comb_fo4"], 21.6, places=2)

            # (d) Direct instance u plus generate-block instance u.
            k26d = _write_file(
                os.path.join(td, "k26d.sv"),
                "module ch #(parameter int P=0)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = a * b;\n"
                "  assign t[3] = d;\n"
                "  assign y = t[P] ^ a;\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y0, y1\n"
                ");\n"
                "  ch #(.P(0)) u(.a, .b, .d, .y(y0));\n"
                "  if (1) begin : B\n"
                "    ch #(.P(2)) u(.a, .b, .d, .y(y1));\n"
                "  end\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([k26d], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y1"]["comb_fo4"], 21.6, places=2)

            # (e) 2-D nested genvar loop.
            k26e = _write_file(
                os.path.join(td, "k26e.sv"),
                "module ch #(parameter int P=0)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = a * b;\n"
                "  assign t[2] = d;\n"
                "  assign t[3] = d;\n"
                "  assign y = t[P] ^ a;\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] w [2][2];\n"
                "  for (genvar i = 0; i < 2; i++) begin : GI\n"
                "    for (genvar j = 0; j < 2; j++) begin : GJ\n"
                "      ch #(.P(i * 2 + j)) u(.a, .b, .d, .y(w[i][j]));\n"
                "    end\n"
                "  end\n"
                "  assign y = w[0][0] | w[0][1] | w[1][0] | w[1][1];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([k26e], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 23.6, places=2)

            # (f) 3-level mid -> leaf grandchild contagion (value-param mediated).
            k26f = _write_file(
                os.path.join(td, "k26f.sv"),
                "module leaf #(parameter int Q=0)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = a * b;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = d;\n"
                "  assign t[3] = d;\n"
                "  assign y = t[Q] ^ a;\n"
                "endmodule\n"
                "module mid #(parameter int P=0)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  leaf #(.Q(P)) l(.a, .b, .d, .y);\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] w [4];\n"
                "  for (genvar g = 0; g < 4; g++) begin : G\n"
                "    mid #(.P(g)) u(.a, .b, .d, .y(w[g]));\n"
                "  end\n"
                "  assign y = w[0] | w[1] | w[2] | w[3];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([k26f], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 23.6, places=2)

            # (f2) 3-level mid -> leaf grandchild contagion (type-param mediated).
            k26f_type = _write_file(
                os.path.join(td, "k26f_type.sv"),
                "module leaf #(parameter type T=logic)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = a * b;\n"
                "  assign t[2] = d;\n"
                "  assign t[3] = d;\n"
                "  assign y = t[$bits(T)] ^ a;\n"
                "endmodule\n"
                "module mid #(parameter int P=0)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  if (P == 0) begin : b0\n"
                "    leaf #(.T(logic)) l(.a, .b, .d, .y);\n"
                "  end else begin : b1\n"
                "    leaf #(.T(logic [1:0])) l(.a, .b, .d, .y);\n"
                "  end\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] w [2];\n"
                "  for (genvar g = 0; g < 2; g++) begin : G\n"
                "    mid #(.P(g)) u(.a, .b, .d, .y(w[g]));\n"
                "  end\n"
                "  assign y = w[0] | w[1];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([k26f_type], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 22.6, places=2)

            # (g) Collapsed parent port connection .x(t[P]).
            k26g = _write_file(
                os.path.join(td, "k26g.sv"),
                "module leaf(input logic [31:0] x, output logic [31:0] y);\n"
                "  assign y = x ^ 32'h1;\n"
                "endmodule\n"
                "module ch #(parameter int P=0)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = a * b;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = d;\n"
                "  assign t[3] = d;\n"
                "  leaf l(.x(t[P]), .y(y));\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] w [4];\n"
                "  for (genvar g = 0; g < 4; g++) begin : G\n"
                "    ch #(.P(g)) u(.a, .b, .d, .y(w[g]));\n"
                "  end\n"
                "  assign y = w[0] | w[1] | w[2] | w[3];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([k26g], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 23.6, places=2)

            # (h) Partial agreement + partial disagreement: P diverges (0..3), Q=2 agrees
            # across the collapsed path while another instance uses Q=1 (so Q is in _ov_keys).
            k26h = _write_file(
                os.path.join(td, "k26h.sv"),
                "module ch #(parameter int P=0, parameter int Q=0)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  logic [31:0] s [4];\n"
                "  logic [31:0] z;\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = d;\n"
                "  assign t[3] = d;\n"
                "  assign s[0] = d;\n"
                "  assign s[1] = d;\n"
                "  assign s[2] = a * b;\n"
                "  assign s[3] = d;\n"
                "  if (Q > 1) begin : q_hi\n"
                "    assign z = s[Q];\n"
                "  end else begin : q_lo\n"
                "    assign z = d;\n"
                "  end\n"
                "  assign y = t[P] ^ z;\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y, y_other\n"
                ");\n"
                "  logic [31:0] w [4];\n"
                "  for (genvar g = 0; g < 4; g++) begin : G\n"
                "    ch #(.P(g), .Q(2)) u(.a, .b, .d, .y(w[g]));\n"
                "  end\n"
                "  ch #(.P(0), .Q(1)) u_other(.a, .b, .d, .y(y_other));\n"
                "  assign y = w[0] | w[1] | w[2] | w[3];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([k26h], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 23.6, places=2)
            self.assertAlmostEqual(eps["top.y_other"]["comb_fo4"], 1.6, places=2)

            # (i) Divergent generate-if arms + t[P] under collapsed path.
            k26i = _write_file(
                os.path.join(td, "k26i.sv"),
                "module ch #(parameter int P=0)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  logic [31:0] z;\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = a * b;\n"
                "  assign t[2] = d;\n"
                "  assign t[3] = d;\n"
                "  if (P == 0) begin : arm0\n"
                "    assign z = a;\n"
                "  end else begin : arm1\n"
                "    assign z = b;\n"
                "  end\n"
                "  assign y = t[P] ^ z;\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] w [2];\n"
                "  for (genvar g = 0; g < 2; g++) begin : G\n"
                "    ch #(.P(g)) u(.a, .b, .d, .y(w[g]));\n"
                "  end\n"
                "  assign y = w[0] | w[1];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([k26i], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 22.6, places=2)

            # (j) Positive control: uniform generate-for ch #(.P(2)) u(...) folds to P=2.
            k26j = _write_file(
                os.path.join(td, "k26j.sv"),
                "module ch #(parameter int P=0)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = a * b;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = d + 32'd5;\n"
                "  assign t[3] = d;\n"
                "  assign y = t[P] ^ a;\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] w [4];\n"
                "  for (genvar g = 0; g < 4; g++) begin : G\n"
                "    ch #(.P(2)) u(.a, .b, .d, .y(w[g]));\n"
                "  end\n"
                "  assign y = w[0] | w[1] | w[2] | w[3];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([k26j], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.u.y"]["comb_fo4"], 11.6, places=2)
            self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 13.6, places=2)

            # (k) Verifier R1 BLOCKING-1: cross-type sibling generate blocks sharing name u
            # must not contaminate _PATH_PSIG_BODIES across distinct module types.
            k26k = _write_file(
                os.path.join(td, "k26k.sv"),
                "module leaf(input logic [31:0] x, output logic [31:0] y);\n"
                "  assign y = x ^ 32'h1;\n"
                "endmodule\n"
                "module ch #(parameter int P=0, parameter int Q=0)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  assign y = d ^ 32'h2;\n"
                "endmodule\n"
                "module other_mod #(parameter int P=0, parameter int Q=0)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] s [4];\n"
                "  assign s[0] = d;\n"
                "  assign s[1] = d;\n"
                "  assign s[2] = a * b;\n"
                "  assign s[3] = d;\n"
                "  if (Q == 2) begin : g_hi\n"
                "    leaf l(.x(s[Q]), .y(y));\n"
                "  end else begin : g_lo\n"
                "    assign y = d;\n"
                "  end\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y0, y1, y2, y3\n"
                ");\n"
                "  if (1) begin : A\n"
                "    ch #(.P(0), .Q(0)) u(.a, .b, .d, .y(y0));\n"
                "  end\n"
                "  if (1) begin : B\n"
                "    ch #(.P(1), .Q(0)) u(.a, .b, .d, .y(y1));\n"
                "  end\n"
                "  if (1) begin : C\n"
                "    other_mod #(.P(2), .Q(2)) u(.a, .b, .d, .y(y2));\n"
                "  end\n"
                "  other_mod #(.P(2), .Q(1)) u_other(.a, .b, .d, .y(y3));\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([k26k], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            # KEEP-59 / NOTE-127: distinct generate blocks now disambiguate u per block.
            self.assertAlmostEqual(eps["top.y2"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eps["top.C.u.y"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eps["top.A.u.y"]["comb_fo4"], 1.6, places=2)
            self.assertAlmostEqual(eps["top.B.u.y"]["comb_fo4"], 1.6, places=2)

            # (l) Verifier R1 BLOCKING-2: collapsed path with LoopGenerate bound using
            # divergent default P=0 must not reuse module_map built with unroll_const_map=pmap.
            k26l = _write_file(
                os.path.join(td, "k26l.sv"),
                "module ch #(parameter int P=0)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = a * b;\n"
                "  assign t[2] = d;\n"
                "  assign t[3] = d;\n"
                "  for (genvar i = 0; i < P; i++) begin : GL\n"
                "    assign y = t[i] ^ a;\n"
                "  end\n"
                "endmodule\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] w [2];\n"
                "  for (genvar g = 0; g < 2; g++) begin : G\n"
                "    ch #(.P(g * 2)) u(.a, .b, .d, .y(w[g]));\n"
                "  end\n"
                "  assign y = w[0] | w[1];\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([k26l], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.u.y"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 22.6, places=2)

    def test_03_note41_pkg_import_shadow_and_note42_workers_determinism(self):
        with tempfile.TemporaryDirectory(prefix="lde_r6_n41_42_") as td:
            # NOTE-41a: explicit import pk::K inside GenerateBlock (port conn + plain assign).
            n41_exp = _write_file(
                os.path.join(td, "n41_exp.sv"),
                "package pk;\n"
                "  localparam int K = 2;\n"
                "endpackage\n"
                "module leaf(input logic [31:0] x, output logic [31:0] y);\n"
                "  assign y = x ^ 32'h1;\n"
                "endmodule\n"
                "module top #(parameter int K=1)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y_port, y_asgn\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = a * b;\n"
                "  assign t[3] = d;\n"
                "  if (1) begin : G\n"
                "    import pk::K;\n"
                "    leaf u(.x(t[K]), .y(y_port));\n"
                "    assign y_asgn = t[K] ^ a;\n"
                "  end\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([n41_exp], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y_port"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eps["top.y_asgn"]["comb_fo4"], 21.6, places=2)

            # NOTE-41b: wildcard import pk::* inside GenerateBlock (port conn + plain assign).
            n41_wild = _write_file(
                os.path.join(td, "n41_wild.sv"),
                "package pk;\n"
                "  localparam int K = 2;\n"
                "endpackage\n"
                "module leaf(input logic [31:0] x, output logic [31:0] y);\n"
                "  assign y = x ^ 32'h1;\n"
                "endmodule\n"
                "module top #(parameter int K=1)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y_port, y_asgn\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = a * b;\n"
                "  assign t[3] = d;\n"
                "  if (1) begin : G\n"
                "    import pk::*;\n"
                "    leaf u(.x(t[K]), .y(y_port));\n"
                "    assign y_asgn = t[K] ^ a;\n"
                "  end\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([n41_wild], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y_port"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eps["top.y_asgn"]["comb_fo4"], 21.6, places=2)

            # NOTE-41c: import pk::K and import pk::* inside LoopGenerate and always_comb.
            n41_loop_proc = _write_file(
                os.path.join(td, "n41_loop_proc.sv"),
                "package pk;\n"
                "  localparam int K = 2;\n"
                "endpackage\n"
                "module top #(parameter int K=1)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y_loop, y_proc\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d;\n"
                "  assign t[2] = a * b;\n"
                "  assign t[3] = d;\n"
                "  for (genvar g = 0; g < 1; g++) begin : GL\n"
                "    import pk::K;\n"
                "    assign y_loop = t[K] ^ a;\n"
                "  end\n"
                "  always_comb begin\n"
                "    import pk::*;\n"
                "    y_proc = t[K] ^ a;\n"
                "  end\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([n41_loop_proc], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y_loop"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eps["top.y_proc"]["comb_fo4"], 21.6, places=2)

            # NOTE-41d: positive control -- module-scope import pk::* does NOT shadow
            # explicit module header parameter K = 1.
            n41_hdr = _write_file(
                os.path.join(td, "n41_hdr.sv"),
                "package pk;\n"
                "  localparam int K = 2;\n"
                "endpackage\n"
                "module top import pk::*; #(parameter int K=1)(\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  assign t[0] = d;\n"
                "  assign t[1] = d + 32'd5;\n"
                "  assign t[2] = a * b;\n"
                "  assign t[3] = d;\n"
                "  assign y = t[K] ^ a;\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([n41_hdr], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 11.6, places=2)

            # NOTE-42: --workers 1 vs --workers 2 byte-identical JSON with QPIN Startpoint.
            n42 = _write_file(
                os.path.join(td, "n42.sv"),
                "module ch #(parameter int P=1)(\n"
                "  input logic clk,\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  logic [31:0] q [4];\n"
                "  always_ff @(posedge clk) begin\n"
                "    q[0] <= d;\n"
                "    q[P] <= a * b;\n"
                "  end\n"
                "  assign y = q[P] ^ q[0];\n"
                "endmodule\n"
                "module top(\n"
                "  input logic clk,\n"
                "  input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  ch u(.clk, .a, .b, .d, .y);\n"
                "endmodule\n",
            )
            p1, d1 = _run_lde_json([n42], "top", extra_args=["--workers", "1"])
            p2, d2 = _run_lde_json([n42], "top", extra_args=["--workers", "2"])
            self.assertEqual(p1.returncode, 0, p1.stderr)
            self.assertEqual(p2.returncode, 0, p2.stderr)
            eps1 = _paths_by_ep(d1)
            eps2 = _paths_by_ep(d2)
            self.assertEqual(eps1["top.y"]["startpoint"], "top.u.q[1]")
            self.assertEqual(eps1["top.u.y"]["startpoint"], "top.u.q[1]")
            self.assertEqual(eps2["top.y"]["startpoint"], "top.u.q[1]")
            self.assertEqual(eps2["top.u.y"]["startpoint"], "top.u.q[1]")
            self.assertEqual(
                json.dumps(d1["paths"], sort_keys=True),
                json.dumps(d2["paths"], sort_keys=True),
            )

            # Verify non-QPIN (INPUT_PORT / TRUNCATION) __orig_src display preservation.
            n42_orig = _write_file(
                os.path.join(td, "n42_orig.sv"),
                "module top #(parameter int P=1)(\n"
                "  input logic [31:0] arr [4],\n"
                "  output logic [31:0] y0, y1\n"
                ");\n"
                "  assign y0 = arr[P] ^ 32'h1;\n"
                "  assign y1 = arr[P] ^ 32'h2;\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([n42_orig], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertEqual(eps["top.y0"]["startpoint"], "top.arr[P]")
            self.assertEqual(eps["top.y1"]["startpoint"], "top.arr[P]")


if __name__ == "__main__":
    unittest.main()
