#!/usr/bin/env python3
"""PR #2 Round 19 review regression suite (KEEP-62, KEEP-63, KEEP-64, KEEP-49 else-arm, KEEP-65)."""

import json
import os
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")


def _run_lde_json(sv_files, top, extra_args=(), env_extra=None, timeout_s=60):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r19_") as td:
        out_j = os.path.join(td, "out.json")
        cmd = [
            sys.executable, "-B", os.path.join(SRC, "lde.py"),
            "--top", top, "--no-report", "--max-paths", "100000",
            "--format", "json", "-o", out_j,
        ]
        cmd.extend(extra_args)
        cmd.extend(sv_files)
        env = os.environ.copy()
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        if env_extra:
            env.update(env_extra)
        proc = subprocess.run(
            cmd, cwd=ROOT, env=env, capture_output=True, text=True, timeout=timeout_s
        )
        data = None
        if os.path.isfile(out_j):
            with open(out_j, "r", encoding="utf-8") as fh:
                data = json.load(fh)
        return proc, data


def _paths_by_ep(data):
    return {p["endpoint"]: p for p in (data or {}).get("paths") or []}


def _ep_delays(data):
    return {p["endpoint"]: p["comb_fo4"] for p in (data or {}).get("paths") or []}


def _write_file(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    return path


class PR2ReviewRound19Test(unittest.TestCase):
    def test_01_keep62_genfor_collision_and_genblk_naming(self):
        with tempfile.TemporaryDirectory(prefix="lde_r19_k62_") as td:
            # Repro A: dead else arm holds colliding instance name `u`.
            sv_a = _write_file(
                os.path.join(td, "repro_a.sv"),
                "module ch #(parameter int N = 32)(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [N-1:0] s;\n"
                "  assign s = a[N-1:0] * b[N-1:0];\n"
                "  assign y = 32'(s);\n"
                "endmodule\n"
                "module xo(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  assign y = a ^ b;\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1, y2);\n"
                "  localparam bit EN = 1;\n"
                "  logic [31:0] w [3];\n"
                "  for (genvar g = 0; g < 3; g++) begin : G\n"
                "    if (EN) begin : on\n"
                "      ch #(.N(8 << g)) u(.a(a), .b(b), .y(w[g]));\n"
                "    end else begin : off\n"
                "      xo u(.a(a), .b(b), .y(w[g]));\n"
                "    end\n"
                "  end\n"
                "  assign y0 = w[0];\n"
                "  assign y1 = w[1];\n"
                "  assign y2 = w[2];\n"
                "endmodule\n",
            )
            pa, da = _run_lde_json([sv_a], "top")
            self.assertEqual(pa.returncode, 0, pa.stdout + pa.stderr)
            eps_a = _ep_delays(da)
            for ep in ("top.y0", "top.y1", "top.y2"):
                self.assertAlmostEqual(eps_a[ep], 20.0, places=2, msg=ep)

            # Repro B: two ordinary for-generates F and G both holding `u`.
            sv_b = _write_file(
                os.path.join(td, "repro_b.sv"),
                "module ch #(parameter int N = 32)(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [N-1:0] s;\n"
                "  assign s = a[N-1:0] * b[N-1:0];\n"
                "  assign y = 32'(s);\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1, y2);\n"
                "  logic [31:0] v [2], w [3];\n"
                "  for (genvar g = 0; g < 2; g++) begin : F\n"
                "    ch #(.N(8)) u(.a(a), .b(b), .y(v[g]));\n"
                "  end\n"
                "  for (genvar g = 0; g < 3; g++) begin : G\n"
                "    ch #(.N(8 << g)) u(.a(a), .b(b), .y(w[g]));\n"
                "  end\n"
                "  assign y0 = v[0] ^ v[1];\n"
                "  assign y1 = w[1];\n"
                "  assign y2 = w[2];\n"
                "endmodule\n",
            )
            pb, db = _run_lde_json([sv_b], "top")
            self.assertEqual(pb.returncode, 0, pb.stdout + pb.stderr)
            eps_b = _ep_delays(db)
            self.assertAlmostEqual(eps_b["top.y0"], 13.6, places=2)
            self.assertAlmostEqual(eps_b["top.y1"], 20.0, places=2)
            self.assertAlmostEqual(eps_b["top.y2"], 20.0, places=2)

            # Repro C: wrapper instantiated in a for-generate (both if-gen and for-gen bodies).
            for kind_name, wr_body in [
                (
                    "ifgen",
                    "  if (1) begin : A ch #(.N(8)) u(.a, .b, .y(y0)); end\n"
                    "  if (1) begin : B ch #(.N(N)) u(.a, .b, .y(y1)); end\n",
                ),
                (
                    "forgen",
                    "  logic [31:0] w0 [1], w1 [1];\n"
                    "  for (genvar k = 0; k < 1; k++) begin : F ch #(.N(8)) u(.a, .b, .y(w0[k])); end\n"
                    "  for (genvar k = 0; k < 1; k++) begin : G ch #(.N(N)) u(.a, .b, .y(w1[k])); end\n"
                    "  assign y0 = w0[0]; assign y1 = w1[0];\n",
                ),
            ]:
                sv_c = _write_file(
                    os.path.join(td, f"repro_c_{kind_name}.sv"),
                    "module ch #(parameter int N = 32)(input logic [31:0] a, b, output logic [31:0] y);\n"
                    "  logic [N-1:0] s;\n"
                    "  assign s = a[N-1:0] * b[N-1:0];\n"
                    "  assign y = 32'(s);\n"
                    "endmodule\n"
                    "module wr #(parameter int N = 32)(input logic [31:0] a, b, output logic [31:0] y0, y1);\n"
                    f"{wr_body}"
                    "endmodule\n"
                    "module top(input logic [31:0] a, b, output logic [31:0] y0, y1, y2);\n"
                    "  logic [31:0] w0 [3], w1 [3];\n"
                    "  for (genvar g = 0; g < 3; g++) begin : L\n"
                    "    wr #(.N(8 << g)) p(.a, .b, .y0(w0[g]), .y1(w1[g]));\n"
                    "  end\n"
                    "  assign y0 = w1[0]; assign y1 = w1[1]; assign y2 = w1[2];\n"
                    "endmodule\n",
                )
                pc, dc = _run_lde_json([sv_c], "top")
                self.assertEqual(pc.returncode, 0, pc.stdout + pc.stderr)
                eps_c = _ep_delays(dc)
                self.assertAlmostEqual(eps_c["top.y2"], 20.0, places=2, msg=kind_name)

            # IEEE 1800-2017 27.6 genblk0<N> naming with explicit genblk2 and forward genblk02.
            sv_gb = _write_file(
                os.path.join(td, "genblk_collision.sv"),
                "module ch #(parameter int N = 32)(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [N-1:0] s;\n"
                "  assign s = a[N-1:0] * b[N-1:0];\n"
                "  assign y = 32'(s);\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1, y2);\n"
                "  if (1) begin : genblk2 ch #(.N(8)) u(.a, .b, .y(y0)); end\n"
                "  if (1) ch #(.N(32)) u(.a, .b, .y(y1));\n"
                "  if (1) begin : genblk02 ch #(.N(8)) u(.a, .b, .y(y2)); end\n"
                "endmodule\n",
            )
            pgb, dgb = _run_lde_json([sv_gb], "top")
            self.assertEqual(pgb.returncode, 0, pgb.stdout + pgb.stderr)
            eps_gb = _ep_delays(dgb)
            self.assertAlmostEqual(eps_gb["top.y0"], 12.0, places=2)
            self.assertAlmostEqual(eps_gb["top.y1"], 20.0, places=2)
            self.assertAlmostEqual(eps_gb["top.y2"], 12.0, places=2)

            # NOTE-134: module signal named genblk1 with asymmetric widths and dead sibling.
            sv_sig = _write_file(
                os.path.join(td, "sig_genblk1.sv"),
                "module ch #(parameter int N = 32)(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [N-1:0] s;\n"
                "  assign s = a[N-1:0] * b[N-1:0];\n"
                "  assign y = 32'(s);\n"
                "endmodule\n"
                "module top(input logic genblk1, input logic [31:0] a, b, output logic [31:0] y0, y1, y2);\n"
                "  if (1) ch #(.N(32)) u(.a, .b, .y(y0));\n"
                "  if (1) ch #(.N(8)) u(.a, .b, .y(y1));\n"
                "  if (0) begin : dead ch #(.N(8)) u(.a, .b, .y(y2)); end\n"
                "  else assign y2 = a ^ b;\n"
                "endmodule\n",
            )
            psig, dsig = _run_lde_json([sv_sig], "top")
            self.assertEqual(psig.returncode, 0, psig.stdout + psig.stderr)
            eps_sig = _ep_delays(dsig)
            self.assertAlmostEqual(eps_sig["top.y0"], 20.0, places=2)
            self.assertAlmostEqual(eps_sig["top.y1"], 12.0, places=2)
            self.assertAlmostEqual(eps_sig["top.y2"], 1.6, places=2)
            self.assertNotIn("top.dead.u.y", eps_sig)

            # EnumType enumerator literals colliding with genblk2/genblk3 + dead arm.
            sv_enum = _write_file(
                os.path.join(td, "enum_genblk.sv"),
                "module ch #(parameter int N = 32)(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [N-1:0] s;\n"
                "  assign s = a[N-1:0] * b[N-1:0];\n"
                "  assign y = 32'(s);\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1, y2);\n"
                "  typedef enum { genblk2, EV1 } e_t;\n"
                "  enum { genblk3, EV2 } ev;\n"
                "  if (1) ch #(.N(8)) u(.a, .b, .y(y0));\n"
                "  if (1) ch #(.N(32)) u(.a, .b, .y(y1));\n"
                "  if (0) begin : dead ch #(.N(8)) u(.a, .b, .y(y2)); end\n"
                "  else assign y2 = a ^ b;\n"
                "endmodule\n",
            )
            penum, denum = _run_lde_json([sv_enum], "top")
            self.assertEqual(penum.returncode, 0, penum.stdout + penum.stderr)
            eps_enum = _ep_delays(denum)
            self.assertAlmostEqual(eps_enum["top.y0"], 12.0, places=2)
            self.assertAlmostEqual(eps_enum["top.y1"], 20.0, places=2)
            self.assertAlmostEqual(eps_enum["top.y2"], 1.6, places=2)
            self.assertNotIn("top.dead.u.y", eps_enum)

            # Non-ANSI port genblk1 and type parameter genblk2.
            sv_na = _write_file(
                os.path.join(td, "nonansi_typeparam_genblk.sv"),
                "module ch #(parameter int N = 32)(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [N-1:0] s;\n"
                "  assign s = a[N-1:0] * b[N-1:0];\n"
                "  assign y = 32'(s);\n"
                "endmodule\n"
                "module top #(parameter type genblk2 = logic)(genblk1, a, b, y0, y1);\n"
                "  input logic genblk1;\n"
                "  input logic [31:0] a, b;\n"
                "  output logic [31:0] y0, y1;\n"
                "  if (1) ch #(.N(32)) u(.a, .b, .y(y0));\n"
                "  if (1) ch #(.N(8)) u(.a, .b, .y(y1));\n"
                "endmodule\n",
            )
            pna, dna = _run_lde_json([sv_na], "top")
            self.assertEqual(pna.returncode, 0, pna.stdout + pna.stderr)
            eps_na = _ep_delays(dna)
            self.assertAlmostEqual(eps_na["top.y0"], 20.0, places=2)
            self.assertAlmostEqual(eps_na["top.y1"], 12.0, places=2)

            # Verifier R2 #1: dead anonymous if (0) / 0-iter for / dead else vs explicit genblk02.
            for nm, body, check_ep, check_val in [
                (
                    "dead_if_else_genblk02",
                    "  if (1) ch #(.N(16)) u(.a, .b, .y(y0));\n"
                    "  if (0) ch #(.N(8)) u(.a, .b, .y(y1));\n"
                    "  else assign y1 = a ^ b;\n"
                    "  if (1) begin : genblk02 ch #(.N(32)) u(.a, .b, .y(y2)); end\n",
                    "top.y1",
                    1.6,
                ),
                (
                    "dead_if_noelse_genblk02",
                    "  if (1) ch #(.N(16)) u(.a, .b, .y(y0));\n"
                    "  if (0) ch #(.N(8)) u(.a, .b, .y(y1));\n"
                    "  if (1) begin : genblk02 ch #(.N(32)) u(.a, .b, .y(y2)); end\n",
                    "top.y1",
                    None,
                ),
                (
                    "dead_else_of_genblk02",
                    "  if (1) ch #(.N(16)) u(.a, .b, .y(y0));\n"
                    "  if (1) begin : genblk02 ch #(.N(32)) u(.a, .b, .y(y2)); end\n"
                    "  else ch #(.N(8)) u(.a, .b, .y(y1));\n",
                    "top.y1",
                    None,
                ),
            ]:
                sv_r2 = _write_file(
                    os.path.join(td, f"{nm}.sv"),
                    "module ch #(parameter int N = 32)(input logic [31:0] a, b, output logic [31:0] y);\n"
                    "  logic [N-1:0] s;\n"
                    "  assign s = a[N-1:0] * b[N-1:0];\n"
                    "  assign y = 32'(s);\n"
                    "endmodule\n"
                    "module top(input logic [31:0] a, b, output logic [31:0] y0, y1, y2);\n"
                    f"{body}"
                    "endmodule\n",
                )
                pr2, dr2 = _run_lde_json([sv_r2], "top")
                self.assertEqual(pr2.returncode, 0, f"{nm}: {pr2.stdout}\n{pr2.stderr}")
                eps_r2 = _ep_delays(dr2)
                self.assertNotIn("top.genblk2.u.y", eps_r2, msg=nm)
                self.assertAlmostEqual(eps_r2["top.y2"], 20.0, places=2, msg=nm)
                if check_val is not None:
                    self.assertAlmostEqual(eps_r2[check_ep], check_val, places=2, msg=nm)

            sv_r2_for = _write_file(
                os.path.join(td, "dead_for_genblk02.sv"),
                "module ch #(parameter int N = 32)(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [N-1:0] s;\n"
                "  assign s = a[N-1:0] * b[N-1:0];\n"
                "  assign y = 32'(s);\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y2);\n"
                "  logic [31:0] w1 [1], w2 [2];\n"
                "  if (1) ch #(.N(16)) u(.a, .b, .y(y0));\n"
                "  for (genvar g = 0; g < 0; g++) ch #(.N(8)) u(.a, .b, .y(w1[g]));\n"
                "  for (genvar g = 0; g < 2; g++) begin : genblk02 ch #(.N(32)) u(.a, .b, .y(w2[g])); end\n"
                "  assign y2 = w2[1];\n"
                "endmodule\n",
            )
            pf2, df2 = _run_lde_json([sv_r2_for], "top")
            self.assertEqual(pf2.returncode, 0, pf2.stdout + pf2.stderr)
            eps_f2 = _ep_delays(df2)
            self.assertNotIn("top.genblk2.u.y", eps_f2)
            self.assertAlmostEqual(eps_f2["top.y2"], 20.0, places=2)

            # Verifier R2 #2 & #3: function/task/always_comb/property/let colliding with genblk2..6.
            sv_r2_decl = _write_file(
                os.path.join(td, "decl_genblk_collisions.sv"),
                "module ch #(parameter int N = 32)(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [N-1:0] s;\n"
                "  assign s = a[N-1:0] * b[N-1:0];\n"
                "  assign y = 32'(s);\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1, y2, y3, y4, y5);\n"
                "  function logic genblk2(logic x); return x; endfunction\n"
                "  task genblk3(); endtask\n"
                "  always_comb begin : genblk4 end\n"
                "  property genblk5; 1; endproperty\n"
                "  let genblk6(x) = x;\n"
                "  if (1) ch #(.N(8)) g1(.a, .b, .y());\n"
                "  if (1) ch #(.N(8)) u(.a, .b, .y(y0));\n"
                "  if (1) ch #(.N(8)) u(.a, .b, .y(y1));\n"
                "  if (1) ch #(.N(8)) u(.a, .b, .y(y2));\n"
                "  if (1) ch #(.N(8)) u(.a, .b, .y(y3));\n"
                "  if (1) ch #(.N(8)) u(.a, .b, .y(y4));\n"
                "  if (1) begin : genblk02 ch #(.N(32)) u(.a, .b, .y(y5)); end\n"
                "endmodule\n",
            )
            pd2, dd2 = _run_lde_json([sv_r2_decl], "top")
            self.assertEqual(pd2.returncode, 0, pd2.stdout + pd2.stderr)
            eps_d2 = _ep_delays(dd2)
            for ep in ("top.y0", "top.y1", "top.y2", "top.y3", "top.y4"):
                self.assertAlmostEqual(eps_d2[ep], 12.0, places=2, msg=ep)
            self.assertAlmostEqual(eps_d2["top.y5"], 20.0, places=2)
            self.assertAlmostEqual(eps_d2["top.genblk002.u.y"], 12.0, places=2)
            self.assertNotIn("top.genblk2.u.y", eps_d2)

            # Two anonymous arms of the same if-generate sharing child name `u`.
            sv_r2_same = _write_file(
                os.path.join(td, "two_anon_same_if.sv"),
                "module ch #(parameter int N = 32)(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [N-1:0] s;\n"
                "  assign s = a[N-1:0] * b[N-1:0];\n"
                "  assign y = 32'(s);\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1);\n"
                "  if (1) ch #(.N(32)) u(.a, .b, .y(y0));\n"
                "  else ch #(.N(8)) u(.a, .b, .y(y1));\n"
                "endmodule\n",
            )
            ps2, ds2 = _run_lde_json([sv_r2_same], "top")
            self.assertEqual(ps2.returncode, 0, ps2.stdout + ps2.stderr)
            eps_s2 = _ep_delays(ds2)
            self.assertAlmostEqual(eps_s2["top.y0"], 20.0, places=2)
            self.assertNotIn("top.y1", eps_s2)

            # Verifier R3: CaseGenerate default-first / default-middle ordering matches pyslang.
            for nm, body, exp_only, exp_val, dead_eps in [
                (
                    "case_def_first_match_def",
                    "  case (9)\n"
                    "    default: ch #(.N(8)) u(.a, .b, .y(y0));\n"
                    "    0: ch #(.N(16)) u(.a, .b, .y(y1));\n"
                    "    1: ch #(.N(32)) u(.a, .b, .y(y2));\n"
                    "  endcase\n",
                    "top.y0",
                    12.0,
                    ("top.y1", "top.y2"),
                ),
                (
                    "case_def_first_match_1",
                    "  case (1)\n"
                    "    default: ch #(.N(8)) u(.a, .b, .y(y0));\n"
                    "    0: ch #(.N(16)) u(.a, .b, .y(y1));\n"
                    "    1: ch #(.N(32)) u(.a, .b, .y(y2));\n"
                    "  endcase\n",
                    "top.y2",
                    20.0,
                    ("top.y0", "top.y1"),
                ),
                (
                    "case_def_mid_match_2",
                    "  case (2)\n"
                    "    0: ch #(.N(8)) u(.a, .b, .y(y0));\n"
                    "    default: ch #(.N(16)) u(.a, .b, .y(y1));\n"
                    "    2: ch #(.N(32)) u(.a, .b, .y(y2));\n"
                    "  endcase\n",
                    "top.y2",
                    20.0,
                    ("top.y0", "top.y1"),
                ),
                (
                    "case_named_def_first_coll_if",
                    "  case (9)\n"
                    "    default: begin : D ch #(.N(32)) u(.a, .b, .y(y0)); end\n"
                    "    0: begin : Z ch #(.N(8)) u(.a, .b, .y(y1)); end\n"
                    "  endcase\n"
                    "  if (1) ch #(.N(8)) u(.a, .b, .y(y2));\n",
                    "top.y0",
                    20.0,
                    ("top.y1",),
                ),
                (
                    "case_def_first_nested_if",
                    "  case (0)\n"
                    "    default: if (0) ch #(.N(8)) u(.a, .b, .y(y0)); else ch #(.N(16)) u(.a, .b, .y(y1));\n"
                    "    0: ch #(.N(32)) u(.a, .b, .y(y2));\n"
                    "  endcase\n",
                    "top.y2",
                    20.0,
                    ("top.y0", "top.y1"),
                ),
                (
                    "if_with_unblocked_case_def_first",
                    "  if (1)\n"
                    "    case (9)\n"
                    "      default: ch #(.N(32)) u(.a, .b, .y(y0));\n"
                    "      0: ch #(.N(8)) u(.a, .b, .y(y1));\n"
                    "    endcase\n"
                    "  else ch #(.N(16)) u(.a, .b, .y(y2));\n",
                    "top.y0",
                    20.0,
                    ("top.y1", "top.y2"),
                ),
            ]:
                sv_cg = _write_file(
                    os.path.join(td, f"{nm}.sv"),
                    "module ch #(parameter int N = 32)(input logic [31:0] a, b, output logic [31:0] y);\n"
                    "  logic [N-1:0] s;\n"
                    "  assign s = a[N-1:0] * b[N-1:0];\n"
                    "  assign y = 32'(s);\n"
                    "endmodule\n"
                    "module top(input logic [31:0] a, b, output logic [31:0] y0, y1, y2);\n"
                    f"{body}"
                    "endmodule\n",
                )
                pcg, dcg = _run_lde_json([sv_cg], "top")
                self.assertEqual(pcg.returncode, 0, f"{nm}: {pcg.stdout}\n{pcg.stderr}")
                eps_cg = _ep_delays(dcg)
                self.assertAlmostEqual(eps_cg[exp_only], exp_val, places=2, msg=f"{nm}: {eps_cg}")
                for dep in dead_eps:
                    self.assertNotIn(dep, eps_cg, msg=f"{nm}: {eps_cg}")

            sv_cg_for = _write_file(
                os.path.join(td, "case_def_first_for.sv"),
                "module ch #(parameter int N = 32)(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [N-1:0] s;\n"
                "  assign s = a[N-1:0] * b[N-1:0];\n"
                "  assign y = 32'(s);\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1);\n"
                "  logic [31:0] w [2];\n"
                "  case (0)\n"
                "    default: for (genvar g = 0; g < 2; g++) ch #(.N(8)) u(.a, .b, .y(w[g]));\n"
                "    0: ch #(.N(32)) u(.a, .b, .y(y1));\n"
                "  endcase\n"
                "  assign y0 = w[0];\n"
                "endmodule\n",
            )
            pcgf, dcgf = _run_lde_json([sv_cg_for], "top")
            self.assertEqual(pcgf.returncode, 0, pcgf.stdout + pcgf.stderr)
            eps_cgf = _ep_delays(dcgf)
            self.assertAlmostEqual(eps_cgf["top.y1"], 20.0, places=2)
            self.assertNotIn("top.y0", eps_cgf)

    def test_02_keep63_slot0_passthrough_and_escaped_label(self):
        with tempfile.TemporaryDirectory(prefix="lde_r19_k63_") as td:
            # Exact KEEP-63 repro: slot 0 of G has N=0 (pass-through).
            sv = _write_file(
                os.path.join(td, "slot0_passthru.sv"),
                "module ch #(parameter int N = 4)(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  always_comb begin\n"
                "    y = a;\n"
                "    for (int i = 0; i < N; i++) y = (y ^ b) + a;\n"
                "  end\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1, y2);\n"
                "  logic [31:0] v [2], w [4];\n"
                "  for (genvar g = 0; g < 2; g++) begin : F\n"
                "    ch #(.N(1)) u(.a(a), .b(b), .y(v[g]));\n"
                "  end\n"
                "  for (genvar g = 0; g < 4; g++) begin : G\n"
                "    ch #(.N(g)) u(.a(a), .b(b), .y(w[g]));\n"
                "  end\n"
                "  assign y0 = v[0] ^ v[1];\n"
                "  assign y1 = w[1];\n"
                "  assign y2 = w[3];\n"
                "endmodule\n",
            )
            p, d = _run_lde_json([sv], "top")
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            eps = _ep_delays(d)
            self.assertIn("top.y0", eps)
            self.assertAlmostEqual(eps["top.y1"], 16.7, places=2)
            self.assertAlmostEqual(eps["top.y2"], 16.7, places=2)

            # Escaped block labels (if-gen and for-gen) and sanitized collision safety.
            sv_esc = _write_file(
                os.path.join(td, "escaped_blk.sv"),
                "module ch #(parameter int N = 32)(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [N-1:0] s;\n"
                "  assign s = a[N-1:0] * b[N-1:0];\n"
                "  assign y = 32'(s);\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1, y2);\n"
                "  if (1) begin : \\lane[0] ch #(.N(32)) u(.a, .b, .y(y0)); end\n"
                "  if (1) begin : lane_0_ ch #(.N(8)) u(.a, .b, .y(y1)); end\n"
                "  logic [31:0] w [2];\n"
                "  for (genvar g = 0; g < 2; g++) begin : \\arr[1] ch #(.N(8 << (2*g))) u(.a, .b, .y(w[g])); end\n"
                "  assign y2 = w[1];\n"
                "endmodule\n",
            )
            pe, de = _run_lde_json([sv_esc], "top")
            self.assertEqual(pe.returncode, 0, pe.stdout + pe.stderr)
            epse = _ep_delays(de)
            self.assertAlmostEqual(epse["top.y0"], 20.0, places=2)
            self.assertAlmostEqual(epse["top.y1"], 12.0, places=2)
            self.assertAlmostEqual(epse["top.y2"], 20.0, places=2)

            # Verifier R1 #1: escaped \genblk2 colliding with unnamed 2nd generate (if and case).
            sv_esc_gb = _write_file(
                os.path.join(td, "esc_genblk2_if.sv"),
                "module ch #(parameter int N = 32)(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [N-1:0] s;\n"
                "  assign s = a[N-1:0] * b[N-1:0];\n"
                "  assign y = 32'(s);\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1);\n"
                "  if (1) begin : \\genblk2  ch #(.N(8)) u(.a, .b, .y(y0)); end\n"
                "  if (1) ch #(.N(32)) u(.a, .b, .y(y1));\n"
                "endmodule\n",
            )
            peg, deg = _run_lde_json([sv_esc_gb], "top")
            self.assertEqual(peg.returncode, 0, peg.stdout + peg.stderr)
            eps_eg = _ep_delays(deg)
            self.assertAlmostEqual(eps_eg["top.y0"], 12.0, places=2)
            self.assertAlmostEqual(eps_eg["top.y1"], 20.0, places=2)

            sv_esc_case = _write_file(
                os.path.join(td, "esc_genblk2_case.sv"),
                "module ch #(parameter int N = 32)(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [N-1:0] s;\n"
                "  assign s = a[N-1:0] * b[N-1:0];\n"
                "  assign y = 32'(s);\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1, y2);\n"
                "  case (1)\n"
                "    1: begin : \\genblk2  ch #(.N(8)) u(.a, .b, .y(y0)); end\n"
                "    default: begin : dead ch #(.N(32)) u(.a, .b, .y(y2)); end\n"
                "  endcase\n"
                "  if (1) ch #(.N(32)) u(.a, .b, .y(y1));\n"
                "endmodule\n",
            )
            pec, dec = _run_lde_json([sv_esc_case], "top")
            self.assertEqual(pec.returncode, 0, pec.stdout + pec.stderr)
            eps_ec = _ep_delays(dec)
            self.assertAlmostEqual(eps_ec["top.y0"], 12.0, places=2)
            self.assertAlmostEqual(eps_ec["top.y1"], 20.0, places=2)
            self.assertNotIn("top.dead.u.y", eps_ec)

            # Verifier R1 #2A: dead arm must not resurrect next to escaped label.
            sv_dead = _write_file(
                os.path.join(td, "esc_dead_arm.sv"),
                "module ch #(parameter int N = 32)(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [N-1:0] s;\n"
                "  assign s = a[N-1:0] * b[N-1:0];\n"
                "  assign y = 32'(s);\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1);\n"
                "  localparam bit EN = 0;\n"
                "  if (1) begin : \\lane[0]  ch #(.N(32)) u(.a, .b, .y(y0)); end\n"
                "  if (EN) begin : dead ch #(.N(8)) u(.a, .b, .y(y1)); end\n"
                "  else assign y1 = a ^ b;\n"
                "endmodule\n",
            )
            pd, dd = _run_lde_json([sv_dead], "top")
            self.assertEqual(pd.returncode, 0, pd.stdout + pd.stderr)
            eps_d = _ep_delays(dd)
            self.assertAlmostEqual(eps_d["top.y0"], 20.0, places=2)
            self.assertAlmostEqual(eps_d["top.y1"], 1.6, places=2)
            self.assertNotIn("top.dead.u.y", eps_d)

            # Verifier R1 #2B: two distinct escaped live arms must not cross-talk.
            sv_xt = _write_file(
                os.path.join(td, "esc_no_crosstalk.sv"),
                "module ch #(parameter int N = 32)(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [N-1:0] s;\n"
                "  assign s = a[N-1:0] * b[N-1:0];\n"
                "  assign y = 32'(s);\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1);\n"
                "  if (1) begin : \\a[0]  ch #(.N(8)) u(.a, .b, .y(y0)); end\n"
                "  if (1) begin : \\b[0]  ch #(.N(32)) u(.a, .b, .y(y1)); end\n"
                "endmodule\n",
            )
            pxt, dxt = _run_lde_json([sv_xt], "top")
            self.assertEqual(pxt.returncode, 0, pxt.stdout + pxt.stderr)
            eps_xt = _ep_delays(dxt)
            self.assertAlmostEqual(eps_xt["top.y0"], 12.0, places=2)
            self.assertAlmostEqual(eps_xt["top.y1"], 20.0, places=2)

    def test_03_keep64_nested_databound_for_xor(self):
        with tempfile.TemporaryDirectory(prefix="lde_r19_k64_") as td:
            cases = [
                (
                    "iter2_add",
                    "for (int i = 0; i < 2; i++) begin for (int j = 0; j < n; j++) acc = acc + d[j]; zz = zz ^ acc; end",
                    23.0,
                ),
                (
                    "iter3_add",
                    "for (int i = 0; i < 3; i++) begin for (int j = 0; j < n; j++) acc = acc + d[j]; zz = zz ^ acc; end",
                    34.3,
                ),
                (
                    "iter4_mul_idx",
                    "for (int i = 0; i < 4; i++) begin for (int j = 0; j < n; j++) acc = acc * d[i*4+j]; zz = zz ^ acc; end",
                    106.0,
                ),
                (
                    "iter3_brk_cont",
                    "for (int i = 0; i < 3; i++) begin for (int j = 0; j < n; j++) begin if (t[i*4+j]) continue; if (d[j] == 8'd0) break; acc = acc + d[i*4+j]; end zz = zz ^ acc; end",
                    None,
                ),
            ]
            for name, body, expected_z in cases:
                sv = _write_file(
                    os.path.join(td, f"k64_{name}.sv"),
                    "module top(input [7:0] a, input [15:0][7:0] d, input [15:0] t, input [2:0] n, output logic [7:0] y, output logic [7:0] z);\n"
                    "  always_comb begin\n"
                    "    logic [7:0] acc, zz;\n"
                    "    acc = a; zz = 8'd0;\n"
                    f"    {body}\n"
                    "    y = acc; z = zz;\n"
                    "  end\n"
                    "endmodule\n",
                )
                p, d = _run_lde_json([sv], "top")
                self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
                by_ep = _paths_by_ep(d)
                eps = {k: v["comb_fo4"] for k, v in by_ep.items()}
                self.assertIn("top.z", eps, msg=name)
                self.assertIn("top.zz", eps, msg=name)
                self.assertGreater(eps["top.z"], eps["top.acc"], msg=f"{name}: {eps}")
                if expected_z is not None:
                    self.assertAlmostEqual(eps["top.z"], expected_z, places=2, msg=name)
                ops = [s["operator"] for s in by_ep["top.z"]["stages"]]
                self.assertTrue(
                    any("Xor" in op for op in ops),
                    msg=f"{name}: missing Xor stage in {ops}",
                )

            # Positive control: single-write identical XOR terms still cancel.
            sv_ctrl = _write_file(
                os.path.join(td, "k64_xor_cancel_ctrl.sv"),
                "module top(input [7:0] a, b, output logic [7:0] z);\n"
                "  logic [7:0] t;\n"
                "  assign t = a + b;\n"
                "  assign z = t ^ t;\n"
                "endmodule\n",
            )
            pc, dc = _run_lde_json([sv_ctrl], "top")
            self.assertEqual(pc.returncode, 0, pc.stdout + pc.stderr)
            self.assertNotIn("top.z", _ep_delays(dc))

    def test_04_keep49_else_arm_unresolved_while(self):
        with tempfile.TemporaryDirectory(prefix="lde_r19_k49_") as td:
            sv = _write_file(
                os.path.join(td, "k49_else.sv"),
                "module top(input logic [127:0] a, b, input logic [7:0] d, e, output logic [7:0] y);\n"
                "  logic [127:0] m; assign m = a * b;\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d;\n"
                "    if (e[7]) c = e;\n"
                "    else begin\n"
                "      i = 0;\n"
                "      while (i < e[2:0]) begin\n"
                "        c = c * m[i*8+:8];\n"
                "        i = i + 1;\n"
                "      end\n"
                "    end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            )
            p, d = _run_lde_json([sv], "top")
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            ep = _paths_by_ep(d)["top.y"]
            self.assertAlmostEqual(ep["comb_fo4"], 69.0, places=2)
            ops = [s["operator"] for s in ep["stages"]]
            self.assertIn("DynSel 128:1", ops)

            # Companion: unit check that _is_runtime_selector_expr recognizes ArtificialSsaSlot
            # and handles shared DAGs in linear time (Verifier R1 non-blocking note).
            if SRC not in sys.path:
                sys.path.insert(0, SRC)
            import delay_calc
            ssa_sel = {
                "kind": "MultiplyExpression",
                "left": {"kind": "ArtificialSsaSlot", "slot_tag": {"kind": "ArtificialTag", "text": "s1"}},
                "right": {"kind": "IntegerLiteralExpression", "literal": {"text": "8"}},
            }
            self.assertTrue(delay_calc._is_runtime_selector_expr(ssa_sel, {}))

            dag = {"kind": "IdentifierName", "identifier": {"text": "top.idx"}}
            for _ in range(24):
                dag = {"kind": "AddExpression", "left": dag, "right": dag}
            orig_eval = delay_calc._eval_const_int
            orig_is_param = delay_calc._is_parameter_name
            delay_calc._eval_const_int = lambda *_a, **_kw: None
            delay_calc._is_parameter_name = lambda *_a, **_kw: False
            try:
                t0 = time.monotonic()
                res_dag = delay_calc._is_runtime_selector_expr(dag, {})
                dt = time.monotonic() - t0
            finally:
                delay_calc._eval_const_int = orig_eval
                delay_calc._is_parameter_name = orig_is_param
            self.assertFalse(res_dag)
            self.assertLess(dt, 0.2, msg=f"shared DAG walk took {dt:.3f}s")

    def test_05_keep65_split_if_else_accumulators(self):
        with tempfile.TemporaryDirectory(prefix="lde_r19_k65_") as td:
            sv = _write_file(
                os.path.join(td, "k65.sv"),
                "module top(input [7:0] a, input [3:0][7:0] d, input [3:0] s, output logic [7:0] y, output logic [7:0] z);\n"
                "  always_comb begin\n"
                "    logic [7:0] acc, zz;\n"
                "    acc = a; zz = 8'd0;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      if (s[i]) acc = acc ^ d[i];\n"
                "      else zz = zz - d[i];\n"
                "      zz = zz ^ acc;\n"
                "    end\n"
                "    y = acc; z = zz;\n"
                "  end\n"
                "endmodule\n",
            )
            p, d = _run_lde_json([sv], "top")
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            ep = _paths_by_ep(d)["top.z"]
            self.assertAlmostEqual(ep["comb_fo4"], 20.0, places=2)
            self.assertIn("Mux 9:1 (priority)", [s["operator"] for s in ep["stages"]])

            sv_single = _write_file(
                os.path.join(td, "k65_single.sv"),
                "module top(input [7:0] a, input [3:0][7:0] d, input [3:0] s, output logic [7:0] z);\n"
                "  always_comb begin\n"
                "    logic [7:0] zz;\n"
                "    zz = a;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      if (s[i]) zz = zz - d[i];\n"
                "      zz = zz ^ d[i];\n"
                "    end\n"
                "    z = zz;\n"
                "  end\n"
                "endmodule\n",
            )
            ps, ds = _run_lde_json([sv_single], "top")
            self.assertEqual(ps.returncode, 0, ps.stdout + ps.stderr)
            eps_s = _paths_by_ep(ds)["top.z"]
            self.assertAlmostEqual(eps_s["comb_fo4"], 19.6, places=2)

            # Positive control: genuine one-hot decoded mux stays decoded.
            sv_oh = _write_file(
                os.path.join(td, "k65_onehot_ctrl.sv"),
                "module top(input [7:0] a, input [3:0][7:0] d, input [3:0] s, output logic [7:0] y);\n"
                "  always_comb begin\n"
                "    y = a;\n"
                "    for (int i = 0; i < 4; i++) if (s[i]) y = d[i];\n"
                "  end\n"
                "endmodule\n",
            )
            po, do = _run_lde_json([sv_oh], "top")
            self.assertEqual(po.returncode, 0, po.stdout + po.stderr)
            ops_o = [s["operator"] for s in _paths_by_ep(do)["top.y"]["stages"]]
            self.assertIn("Mux 5:1 (decoded)", ops_o)

    def test_06_determinism_and_cache(self):
        with tempfile.TemporaryDirectory(prefix="lde_r19_det_") as td:
            sv = _write_file(
                os.path.join(td, "det_r19.sv"),
                "module ch #(parameter int N = 32)(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [N-1:0] s;\n"
                "  assign s = a[N-1:0] * b[N-1:0];\n"
                "  assign y = 32'(s);\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, input [15:0][7:0] d, input [2:0] n, input [3:0] s,\n"
                "           output logic [31:0] y0, y1, output logic [7:0] z_k64, z_k65);\n"
                "  logic [31:0] w [3];\n"
                "  for (genvar g = 0; g < 3; g++) begin : G ch #(.N(8 << g)) u(.a, .b, .y(w[g])); end\n"
                "  if (1) begin : \\lane[0] ch #(.N(8)) u(.a, .b, .y(y0)); end\n"
                "  assign y1 = w[2];\n"
                "  always_comb begin\n"
                "    logic [7:0] acc, zz;\n"
                "    acc = a[7:0]; zz = 8'd0;\n"
                "    for (int i = 0; i < 2; i++) begin for (int j = 0; j < n; j++) acc = acc + d[j]; zz = zz ^ acc; end\n"
                "    z_k64 = zz;\n"
                "  end\n"
                "  always_comb begin\n"
                "    logic [7:0] acc2, zz2;\n"
                "    acc2 = b[7:0]; zz2 = 8'd0;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      if (s[i]) acc2 = acc2 ^ d[i];\n"
                "      else zz2 = zz2 - d[i];\n"
                "      zz2 = zz2 ^ acc2;\n"
                "    end\n"
                "    z_k65 = zz2;\n"
                "  end\n"
                "endmodule\n",
            )
            cache_p = os.path.join(td, "r19.cache")
            p_def, d_def = _run_lde_json([sv], "top")
            p_w1, d_w1 = _run_lde_json([sv], "top", ("--workers", "1"))
            p_w2, d_w2 = _run_lde_json([sv], "top", ("--workers", "2"))
            p_off, d_off = _run_lde_json([sv], "top", env_extra={"LDE_SCANCACHE_OFF": "1"})
            p_cc, d_cc = _run_lde_json([sv], "top", ("--cache", cache_p))
            p_cw, d_cw = _run_lde_json([sv], "top", ("--cache", cache_p))
            for lbl, pr in [("def", p_def), ("w1", p_w1), ("w2", p_w2), ("off", p_off), ("cc", p_cc), ("cw", p_cw)]:
                self.assertEqual(pr.returncode, 0, f"{lbl}: {pr.stdout}\n{pr.stderr}")
            ref = json.dumps(d_def["paths"], sort_keys=True)
            for lbl, dt in [("w1", d_w1), ("w2", d_w2), ("off", d_off), ("cc", d_cc), ("cw", d_cw)]:
                self.assertEqual(json.dumps(dt["paths"], sort_keys=True), ref, msg=lbl)


if __name__ == "__main__":
    unittest.main()
