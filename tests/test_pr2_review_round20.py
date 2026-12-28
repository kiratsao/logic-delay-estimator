#!/usr/bin/env python3
"""PR #2 Round 20 review regression suite (KEEP-66, KEEP-67, KEEP-64/65 residuals, NOTE-136/139)."""

import json
import os
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")


def _run_lde_json(sv_files, top, extra_args=(), env_extra=None, timeout_s=60):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r20_") as td:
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


def _ep_ops(path_obj):
    return [st.get("operator", "") for st in (path_obj or {}).get("stages") or []]


def _write_file(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    return path


class PR2ReviewRound20Test(unittest.TestCase):
    def test_01_keep66_multislot_width_max_and_note139(self):
        with tempfile.TemporaryDirectory(prefix="lde_r20_k66_") as td:
            # Collision repro: growing ID shrinks W.
            sv_coll = _write_file(
                os.path.join(td, "k66_coll.sv"),
                "module ch #(parameter int W = 32, parameter int ID = 0)\n"
                "           (input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [W-1:0] s;\n"
                "  assign s = a[W-1:0] * b[W-1:0];\n"
                "  assign y = 32'(s) ^ 32'(ID);\n"
                "endmodule\n"
                "module xo(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  assign y = a ^ b;\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1, y2, z);\n"
                "  logic [31:0] w [3];\n"
                "  for (genvar g = 0; g < 3; g++) begin : F\n"
                "    ch #(.W(32 >> (2 * g)), .ID(100 * g)) u(.a(a), .b(b), .y(w[g]));\n"
                "  end\n"
                "  if (1) begin : K\n"
                "    xo u(.a(a), .b(b), .y(z));\n"
                "  end\n"
                "  assign y0 = w[0];\n"
                "  assign y1 = w[1];\n"
                "  assign y2 = w[2];\n"
                "endmodule\n",
            )
            pc, dc = _run_lde_json([sv_coll], "top")
            self.assertEqual(pc.returncode, 0, pc.stdout + pc.stderr)
            eps_c = _ep_delays(dc)
            self.assertAlmostEqual(eps_c["top.y0"], 21.6, places=2)
            self.assertAlmostEqual(eps_c["top.z"], 1.6, places=2)

            # FIFO-style DEPTH growing as W shrinks.
            sv_fifo = _write_file(
                os.path.join(td, "k66_fifo.sv"),
                "module ch #(parameter int W = 32, parameter int DEPTH = 4)\n"
                "           (input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [W-1:0] s;\n"
                "  assign s = a[W-1:0] * b[W-1:0];\n"
                "  logic [W-1:0] r;\n"
                "  assign r = s + W'(DEPTH);\n"
                "  assign y = 32'(r);\n"
                "endmodule\n"
                "module xo(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  assign y = a ^ b;\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1, y2, z);\n"
                "  logic [31:0] w [3];\n"
                "  for (genvar g = 0; g < 3; g++) begin : F\n"
                "    ch #(.W(32 >> (2 * g)), .DEPTH(4 << (4 * g))) u(.a(a), .b(b), .y(w[g]));\n"
                "  end\n"
                "  if (1) begin : K\n"
                "    xo u(.a(a), .b(b), .y(z));\n"
                "  end\n"
                "  assign y0 = w[0];\n"
                "  assign y1 = w[1];\n"
                "  assign y2 = w[2];\n"
                "endmodule\n",
            )
            pf, df = _run_lde_json([sv_fifo], "top")
            self.assertEqual(pf.returncode, 0, pf.stdout + pf.stderr)
            self.assertAlmostEqual(_ep_delays(df)["top.y0"], 30.0, places=2)

            # Non-collision variant (no sibling xo u).
            sv_nocoll = _write_file(
                os.path.join(td, "k66_nocoll.sv"),
                "module ch #(parameter int W = 32, parameter int ID = 0)\n"
                "           (input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [W-1:0] s;\n"
                "  assign s = a[W-1:0] * b[W-1:0];\n"
                "  assign y = 32'(s) ^ 32'(ID);\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1, y2);\n"
                "  logic [31:0] w [3];\n"
                "  for (genvar g = 0; g < 3; g++) begin : F\n"
                "    ch #(.W(32 >> (2 * g)), .ID(100 * g)) u(.a(a), .b(b), .y(w[g]));\n"
                "  end\n"
                "  assign y0 = w[0];\n"
                "  assign y1 = w[1];\n"
                "  assign y2 = w[2];\n"
                "endmodule\n",
            )
            pn, dn = _run_lde_json([sv_nocoll], "top")
            self.assertEqual(pn.returncode, 0, pn.stdout + pn.stderr)
            self.assertAlmostEqual(_ep_delays(dn)["top.y0"], 21.6, places=2)

            # Asymmetric two-width slots: (W1=32, W2=4) and (W1=4, W2=32).
            sv_asym = _write_file(
                os.path.join(td, "k66_asym.sv"),
                "module ch #(parameter int W1 = 4, parameter int W2 = 4)\n"
                "           (input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [W1-1:0] s1;\n"
                "  logic [W2-1:0] s2;\n"
                "  assign s1 = a[W1-1:0] * b[W1-1:0];\n"
                "  assign s2 = a[W2-1:0] + b[W2-1:0];\n"
                "  assign y = 32'(s1) ^ 32'(s2);\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1);\n"
                "  logic [31:0] w [2];\n"
                "  for (genvar g = 0; g < 2; g++) begin : F\n"
                "    ch #(.W1(g == 0 ? 32 : 4), .W2(g == 0 ? 4 : 32)) u(.a(a), .b(b), .y(w[g]));\n"
                "  end\n"
                "  assign y0 = w[0];\n"
                "  assign y1 = w[1];\n"
                "endmodule\n",
            )
            pa, da = _run_lde_json([sv_asym], "top")
            self.assertEqual(pa.returncode, 0, pa.stdout + pa.stderr)
            st_s1 = _paths_by_ep(da)["top.u.s1"]["stages"]
            st_s2 = _paths_by_ep(da)["top.u.s2"]["stages"]
            self.assertTrue(any(st.get("operator") == "Mul" and st.get("bit_width") == 32 for st in st_s1), st_s1)
            self.assertTrue(
                any(
                    st.get("operator") in ("Add", "Compound +/- 2-op")
                    and st.get("bit_width") == 32
                    and abs(st.get("delay", 0.0) - 10.0) < 1e-6
                    for st in st_s2
                ),
                st_s2,
            )

            # NOTE-139: slots differing only in a type parameter (valid SV if/else inside genfor).
            sv_tparam = _write_file(
                os.path.join(td, "n139_tparam.sv"),
                "module tm #(parameter type T = logic [7:0])\n"
                "           (input logic [31:0] a, b, output logic [31:0] y);\n"
                "  T s;\n"
                "  assign s = a * b;\n"
                "  assign y = 32'(s);\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1);\n"
                "  logic [31:0] w [2];\n"
                "  for (genvar g = 0; g < 2; g++) begin : F\n"
                "    if (g == 0) begin : A\n"
                "      tm #(.T(logic [7:0])) u(.a(a), .b(b), .y(w[g]));\n"
                "    end else begin : A\n"
                "      tm #(.T(logic [31:0])) u(.a(a), .b(b), .y(w[g]));\n"
                "    end\n"
                "  end\n"
                "  assign y0 = w[0];\n"
                "  assign y1 = w[1];\n"
                "endmodule\n",
            )
            pt, dt = _run_lde_json([sv_tparam], "top")
            self.assertEqual(pt.returncode, 0, pt.stdout + pt.stderr)
            eps_t = _ep_delays(dt)
            self.assertAlmostEqual(eps_t["top.y0"], 20.0, places=2)
            self.assertAlmostEqual(eps_t["top.y1"], 20.0, places=2)

    def test_02_keep67_same_label_arms_and_note136(self):
        with tempfile.TemporaryDirectory(prefix="lde_r20_k67_") as td:
            # Primary repro: wrapper with same-label if/else arms inside generate-for.
            sv_wf = _write_file(
                os.path.join(td, "k67_wf.sv"),
                "module mu(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  assign y = a * b;\n"
                "endmodule\n"
                "module ad(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  assign y = a + b;\n"
                "endmodule\n"
                "module wf #(parameter int L = 1)\n"
                "           (input logic [31:0] a, b, output logic [31:0] z);\n"
                "  if (L == 1) begin : S\n"
                "    mu u(.a(a), .b(b), .y(z));\n"
                "  end else begin : S\n"
                "    ad u(.a(a), .b(b), .y(z));\n"
                "  end\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1, y2);\n"
                "  logic [31:0] w [3];\n"
                "  for (genvar g = 0; g < 3; g++) begin : G\n"
                "    wf #(.L(g)) p(.a(a), .b(b), .z(w[g]));\n"
                "  end\n"
                "  assign y0 = w[0];\n"
                "  assign y1 = w[1];\n"
                "  assign y2 = w[2];\n"
                "endmodule\n",
            )
            pw, dw = _run_lde_json([sv_wf], "top")
            self.assertEqual(pw.returncode, 0, pw.stdout + pw.stderr)
            self.assertNotIn("WIDTH-UNRESOLVED] 2 width-SENSITIVE", pw.stdout + pw.stderr)
            self.assertNotIn("width-SENSITIVE operator(s) billed at width 1", pw.stdout + pw.stderr)
            eps_w = _ep_delays(dw)
            for ep in ("top.y0", "top.y1", "top.y2"):
                self.assertAlmostEqual(eps_w[ep], 20.0, places=2, msg=ep)

            # Parameterized leaf with same-label arms instantiated inside wf with same-label arms.
            sv_leaf = _write_file(
                os.path.join(td, "k67_leaf.sv"),
                "module ad #(parameter int W = 32)\n"
                "           (input logic [31:0] a, b, output logic [31:0] y);\n"
                "  if (W >= 16) begin : S\n"
                "    logic [31:0] t; assign t = a + b; assign y = t;\n"
                "  end else begin : S\n"
                "    logic [31:0] t; assign t = a ^ b; assign y = t;\n"
                "  end\n"
                "endmodule\n"
                "module wf #(parameter int L = 1)\n"
                "           (input logic [31:0] a, b, output logic [31:0] z);\n"
                "  if (L == 1) begin : S\n"
                "    ad #(.W(32)) u(.a(a), .b(b), .y(z));\n"
                "  end else begin : S\n"
                "    ad #(.W(8)) u(.a(a), .b(b), .y(z));\n"
                "  end\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1, y2);\n"
                "  logic [31:0] w [3];\n"
                "  for (genvar g = 0; g < 3; g++) begin : G\n"
                "    wf #(.L(g)) p(.a(a), .b(b), .z(w[g]));\n"
                "  end\n"
                "  assign y0 = w[0];\n"
                "  assign y1 = w[1];\n"
                "  assign y2 = w[2];\n"
                "endmodule\n",
            )
            pl, dl = _run_lde_json([sv_leaf], "top")
            self.assertEqual(pl.returncode, 0, pl.stdout + pl.stderr)
            self.assertNotIn("width-SENSITIVE operator(s) billed at width 1", pl.stdout + pl.stderr)
            eps_l = _ep_delays(dl)
            for ep in ("top.y0", "top.y1", "top.y2"):
                self.assertAlmostEqual(eps_l[ep], 10.0, places=2, msg=ep)

            # Older form: two live blocks A.u / B.u plus same-label parameter arms.
            sv_older = _write_file(
                os.path.join(td, "k67_older.sv"),
                "module ad(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  assign y = a + b;\n"
                "endmodule\n"
                "module wf #(parameter int L = 1)\n"
                "           (input logic [31:0] a, b, output logic [31:0] za, zb);\n"
                "  if (1) begin : A\n"
                "    ad u(.a(a), .b(b), .y(za));\n"
                "  end\n"
                "  if (1) begin : B\n"
                "    ad u(.a(a), .b(b), .y(zb));\n"
                "  end\n"
                "  if (L == 1) begin : S\n"
                "    logic [31:0] t; assign t = a ^ b;\n"
                "  end else begin : S\n"
                "    logic [31:0] t; assign t = a & b;\n"
                "  end\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1);\n"
                "  logic [31:0] wa [3], wb [3];\n"
                "  for (genvar g = 0; g < 3; g++) begin : G\n"
                "    wf #(.L(g)) p(.a(a), .b(b), .za(wa[g]), .zb(wb[g]));\n"
                "  end\n"
                "  assign y0 = wa[0];\n"
                "  assign y1 = wb[0];\n"
                "endmodule\n",
            )
            po, do = _run_lde_json([sv_older], "top")
            self.assertEqual(po.returncode, 0, po.stdout + po.stderr)
            self.assertNotIn("width-SENSITIVE operator(s) billed at width 1", po.stdout + po.stderr)
            eps_o = _ep_delays(do)
            self.assertAlmostEqual(eps_o["top.y0"], 10.0, places=2)
            self.assertAlmostEqual(eps_o["top.y1"], 10.0, places=2)

            # NOTE-136: escaped label \a[0] sanitizing to a_0_ next to real instance a_0_.
            sv_esc = _write_file(
                os.path.join(td, "n136_esc.sv"),
                "module mu(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  assign y = a * b;\n"
                "endmodule\n"
                "module w32(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  mu u(.a(a), .b(b), .y(y));\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1);\n"
                "  if (1) begin : \\a[0]\n"
                "    mu u(.a(a), .b(b), .y(y0));\n"
                "  end\n"
                "  w32 a_0_(.a(a), .b(b), .y(y1));\n"
                "endmodule\n",
            )
            pe, de = _run_lde_json([sv_esc], "top")
            self.assertEqual(pe.returncode, 0, pe.stdout + pe.stderr)
            eps_e = _ep_delays(de)
            self.assertAlmostEqual(eps_e["top.y0"], 20.0, places=2)
            self.assertAlmostEqual(eps_e["top.y1"], 20.0, places=2)

    def test_03_keep64_residual_inline_loop_conds(self):
        with tempfile.TemporaryDirectory(prefix="lde_r20_k64_") as td:
            cases = [
                (
                    "for_basic.sv",
                    "module top(input [7:0] a, b, c, input [15:0][7:0] d, input [15:0] s, "
                    "input [2:0] n, input [2:0] m, output logic [7:0] y, output logic [7:0] z);\n"
                    "  function automatic logic [7:0] f(input logic [7:0] x, input logic [2:0] k);\n"
                    "    logic [7:0] r; r = x;\n"
                    "    for (int j = 0; j < k; j++) r = r + d[j];\n"
                    "    return r;\n"
                    "  endfunction\n"
                    "  assign y = f(a, n); assign z = f(a, n) ^ f(a, m);\n"
                    "endmodule\n",
                    {"top.y": 6.0, "top.z": 7.6},
                ),
                (
                    "for_xor3.sv",
                    "module top(input [7:0] a, b, input [15:0][7:0] d, "
                    "input [2:0] n, input [2:0] m, output logic [7:0] z);\n"
                    "  function automatic logic [7:0] f(input logic [7:0] x, input logic [2:0] k);\n"
                    "    logic [7:0] r; r = x;\n"
                    "    for (int j = 0; j < k; j++) r = r + d[j];\n"
                    "    return r;\n"
                    "  endfunction\n"
                    "  assign z = f(a, n) ^ b ^ f(a, m);\n"
                    "endmodule\n",
                    {"top.z": 9.2},
                ),
                (
                    "while_basic.sv",
                    "module top(input [7:0] a, input [15:0][7:0] d, "
                    "input [2:0] n, input [2:0] m, output logic [7:0] z);\n"
                    "  function automatic logic [7:0] f(input logic [7:0] x, input logic [2:0] k);\n"
                    "    logic [7:0] r; logic [2:0] j; r = x; j = 0;\n"
                    "    while (j < k) begin r = r + d[j]; j = j + 1; end\n"
                    "    return r;\n"
                    "  endfunction\n"
                    "  assign z = f(a, n) ^ f(a, m);\n"
                    "endmodule\n",
                    {"top.z": 7.6},
                ),
                (
                    "dowhile_basic.sv",
                    "module top(input [7:0] a, input [15:0][7:0] d, "
                    "input [2:0] n, input [2:0] m, output logic [7:0] z);\n"
                    "  function automatic logic [7:0] f(input logic [7:0] x, input logic [2:0] k);\n"
                    "    logic [7:0] r; logic [2:0] j; r = x; j = 0;\n"
                    "    do begin r = r + d[j]; j = j + 1; end while (j < k);\n"
                    "    return r;\n"
                    "  endfunction\n"
                    "  assign z = f(a, n) ^ f(a, m);\n"
                    "endmodule\n",
                    {"top.z": 7.6},
                ),
                (
                    "repeat_basic.sv",
                    "module top(input [7:0] a, input [15:0][7:0] d, "
                    "input [2:0] n, input [2:0] m, output logic [7:0] z);\n"
                    "  function automatic logic [7:0] f(input logic [7:0] x, input logic [2:0] k);\n"
                    "    logic [7:0] r; r = x;\n"
                    "    repeat (k) r = r + d[0];\n"
                    "    return r;\n"
                    "  endfunction\n"
                    "  assign z = f(a, n) ^ f(a, m);\n"
                    "endmodule\n",
                    {"top.z": 7.6},
                ),
                (
                    "always_comb_basic.sv",
                    "module top(input [7:0] a, input [15:0][7:0] d, "
                    "input [2:0] n, input [2:0] m, output logic [7:0] z);\n"
                    "  function automatic logic [7:0] f(input logic [7:0] x, input logic [2:0] k);\n"
                    "    logic [7:0] r; r = x;\n"
                    "    for (int j = 0; j < k; j++) r = r + d[j];\n"
                    "    return r;\n"
                    "  endfunction\n"
                    "  always_comb z = f(a, n) ^ f(a, m);\n"
                    "endmodule\n",
                    {"top.z": 7.6},
                ),
            ]
            for fname, text, expected in cases:
                sv = _write_file(os.path.join(td, fname), text)
                proc, data = _run_lde_json([sv], "top")
                self.assertEqual(proc.returncode, 0, f"{fname}: {proc.stdout}{proc.stderr}")
                eps = _ep_delays(data)
                for ep, want in expected.items():
                    self.assertIn(ep, eps, f"{fname}: missing {ep}")
                    self.assertAlmostEqual(eps[ep], want, places=2, msg=f"{fname}:{ep}")

    def test_04_keep65_residual_selfref_mux_guard_and_controls(self):
        with tempfile.TemporaryDirectory(prefix="lde_r20_k65_") as td:
            sv_main = _write_file(
                os.path.join(td, "k65_main.sv"),
                "module top(input [7:0] a, b, input [7:0][7:0] d, input [7:0] s, "
                "output logic [7:0] y, output logic [7:0] z);\n"
                "  always_comb begin\n"
                "    logic [7:0] acc, zz;\n"
                "    acc = a; zz = 8'd0;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      if (s[i]) acc = d[i]; else zz = d[i]; zz = zz + acc;\n"
                "    end\n"
                "    y = acc; z = zz;\n"
                "  end\n"
                "endmodule\n",
            )
            pm, dm = _run_lde_json([sv_main], "top")
            self.assertEqual(pm.returncode, 0, pm.stdout + pm.stderr)
            by_ep_m = _paths_by_ep(dm)
            self.assertAlmostEqual(by_ep_m["top.z"]["comb_fo4"], 24.7, places=2)
            self.assertTrue(any("Mux 9:1 (priority)" in op for op in _ep_ops(by_ep_m["top.z"])))
            self.assertAlmostEqual(by_ep_m["top.y"]["comb_fo4"], 5.1, places=2)
            self.assertTrue(any("Mux 5:1 (decoded)" in op for op in _ep_ops(by_ep_m["top.y"])))

            sv_cond = _write_file(
                os.path.join(td, "k65_cond.sv"),
                "module top(input [7:0] a, b, input [7:0][7:0] d, input [7:0] s, "
                "output logic [7:0] y, output logic [7:0] z);\n"
                "  always_comb begin\n"
                "    logic [7:0] acc, zz;\n"
                "    acc = a; zz = 8'd0;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      if (s[i]) acc = d[i]; else zz = zz + acc;\n"
                "    end\n"
                "    y = acc; z = zz;\n"
                "  end\n"
                "endmodule\n",
            )
            pc, dc = _run_lde_json([sv_cond], "top")
            self.assertEqual(pc.returncode, 0, pc.stdout + pc.stderr)
            ops_cz = _ep_ops(_paths_by_ep(dc)["top.z"])
            self.assertTrue(any("(priority)" in op for op in ops_cz), ops_cz)

            sv_dec = _write_file(
                os.path.join(td, "k65_dec.sv"),
                "module top(input [7:0] a, input [7:0][7:0] d, input [7:0] s, output logic [7:0] y);\n"
                "  always_comb begin\n"
                "    y = a;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      if (s[i]) y = d[i];\n"
                "    end\n"
                "  end\n"
                "endmodule\n",
            )
            pd, dd = _run_lde_json([sv_dec], "top")
            self.assertEqual(pd.returncode, 0, pd.stdout + pd.stderr)
            by_ep_d = _paths_by_ep(dd)
            self.assertAlmostEqual(by_ep_d["top.y"]["comb_fo4"], 5.1, places=2)
            self.assertTrue(any("Mux 5:1 (decoded)" in op for op in _ep_ops(by_ep_d["top.y"])))

            # Struct-field sibling control: in_pkts[idx].data must not flag nxt.data as self-ref.
            sv_struct = _write_file(
                os.path.join(td, "k65_struct_ctrl.sv"),
                "module top(\n"
                "  input logic [1:0] idx,\n"
                "  input struct packed { logic [1:0] op; logic [7:0] data; } [3:0] in_pkts,\n"
                "  output logic [7:0] out_data\n"
                ");\n"
                "  struct packed { logic [1:0] op; logic [7:0] data; } nxt;\n"
                "  always_comb begin\n"
                "    nxt = in_pkts[idx];\n"
                "    if (in_pkts[idx].op == 2'd1)\n"
                "      nxt.data = in_pkts[idx].data + 8'd1;\n"
                "    else if (in_pkts[idx].op == 2'd2)\n"
                "      nxt.data = in_pkts[idx].data - 8'd1;\n"
                "  end\n"
                "  assign out_data = nxt.data;\n"
                "endmodule\n",
            )
            ps, ds = _run_lde_json([sv_struct], "top")
            self.assertEqual(ps.returncode, 0, ps.stdout + ps.stderr)
            ops_s = _ep_ops(_paths_by_ep(ds)["top.out_data"])
            self.assertFalse(any("(priority)" in op for op in ops_s), ops_s)

    def test_05_determinism_and_cache_parity(self):
        with tempfile.TemporaryDirectory(prefix="lde_r20_det_") as td:
            cdir = os.path.join(td, "cache")
            fixtures = [
                (
                    "d_k66.sv",
                    "module ch #(parameter int W = 32, parameter int ID = 0)\n"
                    "           (input logic [31:0] a, b, output logic [31:0] y);\n"
                    "  logic [W-1:0] s;\n"
                    "  assign s = a[W-1:0] * b[W-1:0];\n"
                    "  assign y = 32'(s) ^ 32'(ID);\n"
                    "endmodule\n"
                    "module xo(input logic [31:0] a, b, output logic [31:0] y);\n"
                    "  assign y = a ^ b;\n"
                    "endmodule\n"
                    "module top(input logic [31:0] a, b, output logic [31:0] y0, z);\n"
                    "  logic [31:0] w [3];\n"
                    "  for (genvar g = 0; g < 3; g++) begin : F\n"
                    "    ch #(.W(32 >> (2 * g)), .ID(100 * g)) u(.a(a), .b(b), .y(w[g]));\n"
                    "  end\n"
                    "  if (1) begin : K\n"
                    "    xo u(.a(a), .b(b), .y(z));\n"
                    "  end\n"
                    "  assign y0 = w[0];\n"
                    "endmodule\n",
                ),
                (
                    "d_k67.sv",
                    "module mu(input logic [31:0] a, b, output logic [31:0] y); assign y = a * b; endmodule\n"
                    "module ad(input logic [31:0] a, b, output logic [31:0] y); assign y = a + b; endmodule\n"
                    "module wf #(parameter int L = 1)(input logic [31:0] a, b, output logic [31:0] z);\n"
                    "  if (L == 1) begin : S mu u(.a(a), .b(b), .y(z)); end\n"
                    "  else begin : S ad u(.a(a), .b(b), .y(z)); end\n"
                    "endmodule\n"
                    "module top(input logic [31:0] a, b, output logic [31:0] y0, y1);\n"
                    "  logic [31:0] w [3];\n"
                    "  for (genvar g = 0; g < 3; g++) begin : G\n"
                    "    wf #(.L(g)) p(.a(a), .b(b), .z(w[g]));\n"
                    "  end\n"
                    "  assign y0 = w[0]; assign y1 = w[1];\n"
                    "endmodule\n",
                ),
                (
                    "d_k64.sv",
                    "module top(input [7:0] a, input [15:0][7:0] d, input [2:0] n, input [2:0] m, "
                    "output logic [7:0] z);\n"
                    "  function automatic logic [7:0] f(input logic [7:0] x, input logic [2:0] k);\n"
                    "    logic [7:0] r; r = x;\n"
                    "    for (int j = 0; j < k; j++) r = r + d[j];\n"
                    "    return r;\n"
                    "  endfunction\n"
                    "  assign z = f(a, n) ^ f(a, m);\n"
                    "endmodule\n",
                ),
                (
                    "d_k65.sv",
                    "module top(input [7:0] a, input [7:0][7:0] d, input [7:0] s, "
                    "output logic [7:0] y, output logic [7:0] z);\n"
                    "  always_comb begin\n"
                    "    logic [7:0] acc, zz;\n"
                    "    acc = a; zz = 8'd0;\n"
                    "    for (int i = 0; i < 4; i++) begin\n"
                    "      if (s[i]) acc = d[i]; else zz = d[i]; zz = zz + acc;\n"
                    "    end\n"
                    "    y = acc; z = zz;\n"
                    "  end\n"
                    "endmodule\n",
                ),
            ]
            for idx, (fname, text) in enumerate(fixtures):
                sv = _write_file(os.path.join(td, fname), text)
                fcdir = os.path.join(cdir, f"c{idx}")
                p0, d0 = _run_lde_json([sv], "top")
                p1, d1 = _run_lde_json([sv], "top", extra_args=("--workers", "2"))
                p2, d2 = _run_lde_json([sv], "top", extra_args=("--cache", fcdir))
                p3, d3 = _run_lde_json([sv], "top", extra_args=("--cache", fcdir))
                p4, d4 = _run_lde_json([sv], "top", env_extra={"LDE_SCANCACHE_OFF": "1"})
                for tag, pr in (("def", p0), ("w2", p1), ("cold", p2), ("warm", p3), ("nosc", p4)):
                    self.assertEqual(pr.returncode, 0, f"{fname}/{tag}: {pr.stdout}{pr.stderr}")
                base = _ep_delays(d0)
                for tag, dd in (("w2", d1), ("cold", d2), ("warm", d3), ("nosc", d4)):
                    self.assertEqual(_ep_delays(dd), base, f"{fname}/{tag} drift")

    def test_06_r1_verifier_regressions(self):
        if SRC not in sys.path:
            sys.path.insert(0, SRC)
        import delay_calc

        with tempfile.TemporaryDirectory(prefix="lde_r20_r1_") as td:
            # NOTE-136 chained sibling collision (single-segment and two-segment).
            sv_n136_1 = _write_file(
                os.path.join(td, "n136_chain.sv"),
                "module mu(input logic [31:0] a, b, output logic [31:0] y); assign y = a * b; endmodule\n"
                "module ad(input logic [31:0] a, b, output logic [31:0] y); assign y = a + b; endmodule\n"
                "module xo(input logic [31:0] a, b, output logic [31:0] y); assign y = a ^ b; endmodule\n"
                "module w32(input logic [31:0] a, b, output logic [31:0] y); ad u(.a(a), .b(b), .y(y)); endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1, y2, y3);\n"
                "  if (1) begin : \\a[0]\n"
                "    mu u(.a(a), .b(b), .y(y0));\n"
                "  end\n"
                "  if (1) begin : K\n"
                "    xo u(.a(a), .b(b), .y(y1));\n"
                "  end\n"
                "  w32 a_0_(.a(a), .b(b), .y(y2));\n"
                "  w32 a_0___g0(.a(a), .b(b), .y(y3));\n"
                "endmodule\n",
            )
            p1a, d1a = _run_lde_json([sv_n136_1], "top")
            self.assertEqual(p1a.returncode, 0, p1a.stdout + p1a.stderr)
            e1a = _ep_delays(d1a)
            self.assertAlmostEqual(e1a["top.y0"], 20.0, places=2)
            self.assertAlmostEqual(e1a["top.y1"], 1.6, places=2)
            self.assertAlmostEqual(e1a["top.y2"], 10.0, places=2)
            self.assertAlmostEqual(e1a["top.y3"], 10.0, places=2)

            sv_n136_2 = _write_file(
                os.path.join(td, "n136_2seg.sv"),
                "module mu(input logic [31:0] a, b, output logic [31:0] y); assign y = a * b; endmodule\n"
                "module ad(input logic [31:0] a, b, output logic [31:0] y); assign y = a + b; endmodule\n"
                "module leaf(input logic [31:0] a, b, output logic [31:0] y); ad u(.a(a), .b(b), .y(y)); endmodule\n"
                "module mid(input logic [31:0] a, b, output logic [31:0] y); leaf B(.a(a), .b(b), .y(y)); endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1, y2);\n"
                "  if (1) begin : \\a[0]\n"
                "    if (1) begin : B\n"
                "      mu u(.a(a), .b(b), .y(y0));\n"
                "    end\n"
                "  end\n"
                "  mid a_0_(.a(a), .b(b), .y(y1));\n"
                "  mid a_0___g0(.a(a), .b(b), .y(y2));\n"
                "endmodule\n",
            )
            p1b, d1b = _run_lde_json([sv_n136_2], "top")
            self.assertEqual(p1b.returncode, 0, p1b.stdout + p1b.stderr)
            e1b = _ep_delays(d1b)
            self.assertAlmostEqual(e1b["top.y0"], 20.0, places=2)
            self.assertAlmostEqual(e1b["top.y1"], 10.0, places=2)
            self.assertAlmostEqual(e1b["top.y2"], 10.0, places=2)

            # KEEP-64 R1: 2a (conservative for inside while), 2b (init/step/lim), 2c (const body).
            k64_r1_cases = [
                (
                    "k64_2a_while_for.sv",
                    "module top(input [7:0] a, input [15:0][7:0] d, input en, "
                    "input [2:0] n, input [2:0] m, output logic [7:0] y, output logic [7:0] z);\n"
                    "  function automatic logic [7:0] f(input logic [7:0] x, input logic e, input logic [2:0] k);\n"
                    "    logic [7:0] r; r = x;\n"
                    "    while (e) begin for (int j = 0; j < k; j++) r = r + d[j]; end\n"
                    "    return r;\n"
                    "  endfunction\n"
                    "  assign y = f(a, en, n); assign z = f(a, en, n) ^ f(a, en, m);\n"
                    "endmodule\n",
                    7.6,
                ),
                (
                    "k64_2b_init.sv",
                    "module top(input [7:0] a, input [15:0][7:0] d, "
                    "input [2:0] n, input [2:0] m, output logic [7:0] y, output logic [7:0] z);\n"
                    "  function automatic logic [7:0] f(input logic [7:0] x, input logic [2:0] k);\n"
                    "    logic [7:0] r; r = x;\n"
                    "    for (int j = k; j < 8; j++) r = r + d[j];\n"
                    "    return r;\n"
                    "  endfunction\n"
                    "  assign y = f(a, n); assign z = f(a, n) ^ f(a, m);\n"
                    "endmodule\n",
                    7.6,
                ),
                (
                    "k64_2b_step.sv",
                    "module top(input [7:0] a, input [15:0][7:0] d, "
                    "input [2:0] n, input [2:0] m, output logic [7:0] y, output logic [7:0] z);\n"
                    "  function automatic logic [7:0] f(input logic [7:0] x, input logic [2:0] k);\n"
                    "    logic [7:0] r; r = x;\n"
                    "    for (int j = 0; j < 8; j = j + k) r = r + d[j];\n"
                    "    return r;\n"
                    "  endfunction\n"
                    "  assign y = f(a, n); assign z = f(a, n) ^ f(a, m);\n"
                    "endmodule\n",
                    7.6,
                ),
                (
                    "k64_2b_lim.sv",
                    "module top(input [7:0] a, input [15:0][7:0] d, "
                    "input [2:0] n, input [2:0] m, output logic [7:0] y, output logic [7:0] z);\n"
                    "  function automatic logic [7:0] f(input logic [7:0] x, input logic [2:0] k);\n"
                    "    logic [7:0] r; r = x;\n"
                    "    for (int k_i = 0, lim = k; k_i < lim; k_i++) r = r + d[k_i];\n"
                    "    return r;\n"
                    "  endfunction\n"
                    "  assign y = f(a, n); assign z = f(a, n) ^ f(a, m);\n"
                    "endmodule\n",
                    7.6,
                ),
            ]
            for fn, txt, want_z in k64_r1_cases:
                sv = _write_file(os.path.join(td, fn), txt)
                pr, dt = _run_lde_json([sv], "top")
                self.assertEqual(pr.returncode, 0, f"{fn}: {pr.stdout}{pr.stderr}")
                ep = _ep_delays(dt)
                self.assertIn("top.z", ep, fn)
                self.assertAlmostEqual(ep["top.z"], want_z, places=2, msg=fn)

            sv_2c = _write_file(
                os.path.join(td, "k64_2c_const.sv"),
                "module top(input [7:0] a, input [2:0] n, input [2:0] m, "
                "output logic [7:0] y, output logic [7:0] z);\n"
                "  function automatic logic [7:0] f(input logic [7:0] x, input logic [2:0] k);\n"
                "    logic [7:0] r; r = 8'd0;\n"
                "    for (int j = 0; j < k; j++) r = r + 8'd1;\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(a, n); assign z = f(a, n) ^ f(a, m);\n"
                "endmodule\n",
            )
            p2c, d2c = _run_lde_json([sv_2c], "top")
            self.assertEqual(p2c.returncode, 0, p2c.stdout + p2c.stderr)
            e2c = _ep_delays(d2c)
            self.assertIn("top.y", e2c)
            self.assertIn("top.z", e2c)
            self.assertGreater(e2c["top.y"], 0.0)
            self.assertGreater(e2c["top.z"], e2c["top.y"])

            # KEEP-65 R1: 3a (whole vs field struct self-ref), 3b (arr[0] vs arr[idx]).
            sv_3a1 = _write_file(
                os.path.join(td, "k65_3a1.sv"),
                "module top(input [3:0][7:0] d, input [3:0] s, output logic [7:0] z);\n"
                "  struct packed { logic [7:0] g; logic [7:0] f; } nxt;\n"
                "  always_comb begin\n"
                "    nxt = 16'd0;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      if (s[i]) nxt.f = d[i]; else nxt = {d[i], nxt.f};\n"
                "    end\n"
                "    z = nxt.f;\n"
                "  end\n"
                "endmodule\n",
            )
            p3a1, d3a1 = _run_lde_json([sv_3a1], "top")
            self.assertEqual(p3a1.returncode, 0, p3a1.stdout + p3a1.stderr)
            self.assertTrue(
                any("(priority)" in op for op in _ep_ops(_paths_by_ep(d3a1)["top.z"])),
                _ep_ops(_paths_by_ep(d3a1)["top.z"]),
            )

            sv_3a2 = _write_file(
                os.path.join(td, "k65_3a2.sv"),
                "module top(input [3:0][7:0] d, input [3:0] s, output logic [7:0] z);\n"
                "  struct packed { logic [7:0] g; logic [7:0] f; } nxt;\n"
                "  always_comb begin\n"
                "    nxt = 16'd0;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      if (s[i]) nxt = {d[i], d[i]}; else nxt.f = d[i];\n"
                "      nxt = {d[i], nxt.f};\n"
                "    end\n"
                "    z = nxt.g;\n"
                "  end\n"
                "endmodule\n",
            )
            p3a2, d3a2 = _run_lde_json([sv_3a2], "top")
            self.assertEqual(p3a2.returncode, 0, p3a2.stdout + p3a2.stderr)
            e3a2 = _paths_by_ep(d3a2)
            self.assertTrue(
                any("(priority)" in op for op in _ep_ops(e3a2["top.nxt"])),
                _ep_ops(e3a2["top.nxt"]),
            )
            self.assertTrue(
                any("(priority)" in op for op in _ep_ops(e3a2["top.z"])),
                _ep_ops(e3a2["top.z"]),
            )

            sv_3b = _write_file(
                os.path.join(td, "k65_3b.sv"),
                "module top(input [3:0][7:0] d, input [3:0] s, input [1:0] idx, output logic [7:0] z);\n"
                "  logic [3:0][7:0] arr;\n"
                "  always_comb begin\n"
                "    arr = '0;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      if (s[i]) arr[0] = d[i]; else arr[0] = arr[idx];\n"
                "    end\n"
                "    z = arr[0];\n"
                "  end\n"
                "endmodule\n",
            )
            p3b, d3b = _run_lde_json([sv_3b], "top")
            self.assertEqual(p3b.returncode, 0, p3b.stdout + p3b.stderr)
            self.assertTrue(
                any("(priority)" in op for op in _ep_ops(_paths_by_ep(d3b)["top.z"])),
                _ep_ops(_paths_by_ep(d3b)["top.z"]),
            )

            # NOTE-1 2D generate-for retains W=32 alt body.
            sv_2d = _write_file(
                os.path.join(td, "n1_2d_genfor.sv"),
                "module ch #(parameter int W = 32, parameter int ID = 0)\n"
                "           (input logic [31:0] a, b, output logic [31:0] y);\n"
                "  logic [W-1:0] s;\n"
                "  assign s = a[W-1:0] * b[W-1:0];\n"
                "  assign y = 32'(s) ^ 32'(ID);\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0);\n"
                "  logic [31:0] w [2][2];\n"
                "  for (genvar r = 0; r < 2; r++) begin : R\n"
                "    for (genvar c = 0; c < 2; c++) begin : C\n"
                "      ch #(.W((r == 0 && c == 0) ? 32 : 2), .ID(100 * (2 * r + c))) u(.a(a), .b(b), .y(w[r][c]));\n"
                "    end\n"
                "  end\n"
                "  assign y0 = w[0][0];\n"
                "endmodule\n",
            )
            p2d, d2d = _run_lde_json([sv_2d], "top")
            self.assertEqual(p2d.returncode, 0, p2d.stdout + p2d.stderr)
            self.assertAlmostEqual(_ep_delays(d2d)["top.y0"], 21.6, places=2)

            # KEEP-67 unselected arm (no dead mu leak) and multi-level collision.
            sv_unsel = _write_file(
                os.path.join(td, "k67_unsel.sv"),
                "module mu(input logic [31:0] a, b, output logic [31:0] y); assign y = a * b; endmodule\n"
                "module ad(input logic [31:0] a, b, output logic [31:0] y); assign y = a + b; endmodule\n"
                "module wf #(parameter int L = 0)(input logic [31:0] a, b, output logic [31:0] z);\n"
                "  if (L == 1) begin : S mu u(.a(a), .b(b), .y(z)); end\n"
                "  else begin : S ad u(.a(a), .b(b), .y(z)); end\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0);\n"
                "  logic [31:0] w [2];\n"
                "  for (genvar g = 0; g < 2; g++) begin : G\n"
                "    wf #(.L(0)) p(.a(a), .b(b), .z(w[g]));\n"
                "  end\n"
                "  assign y0 = w[0];\n"
                "endmodule\n",
            )
            pu, du = _run_lde_json([sv_unsel], "top")
            self.assertEqual(pu.returncode, 0, pu.stdout + pu.stderr)
            self.assertAlmostEqual(_ep_delays(du)["top.y0"], 10.0, places=2)

            sv_ml = _write_file(
                os.path.join(td, "k67_multilevel.sv"),
                "module mu(input logic [31:0] a, b, output logic [31:0] y); assign y = a * b; endmodule\n"
                "module ad(input logic [31:0] a, b, output logic [31:0] y); assign y = a + b; endmodule\n"
                "module wf #(parameter int L = 1)(input logic [31:0] a, b, output logic [31:0] z);\n"
                "  if (L == 1) begin : S mu u(.a(a), .b(b), .y(z)); end\n"
                "  else begin : S ad u(.a(a), .b(b), .y(z)); end\n"
                "endmodule\n"
                "module mid #(parameter int L = 1)(input logic [31:0] a, b, output logic [31:0] z);\n"
                "  wf #(.L(L)) inner(.a(a), .b(b), .z(z));\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1);\n"
                "  logic [31:0] w [2];\n"
                "  for (genvar g = 0; g < 2; g++) begin : G\n"
                "    mid #(.L(g)) p(.a(a), .b(b), .z(w[g]));\n"
                "  end\n"
                "  assign y0 = w[0]; assign y1 = w[1];\n"
                "endmodule\n",
            )
            pml, dml = _run_lde_json([sv_ml], "top")
            self.assertEqual(pml.returncode, 0, pml.stdout + pml.stderr)
            eml = _ep_delays(dml)
            self.assertAlmostEqual(eml["top.y0"], 20.0, places=2)
            self.assertAlmostEqual(eml["top.y1"], 20.0, places=2)

        # KEEP-65 3c and NOTE-3 direct unit probes on _mux_branches_selfref.
        br_nested = [{
            "kind": "ScopedName",
            "left": {
                "kind": "IdentifierSelectName",
                "identifier": {"text": "top.arr"},
                "selectors": [{
                    "kind": "ElementSelect",
                    "selector": {
                        "kind": "IdentifierSelectName",
                        "identifier": {"text": "idx"},
                        "selectors": [{
                            "kind": "ElementSelect",
                            "selector": {"kind": "IntegerLiteralExpression", "literal": {"text": "0"}},
                        }],
                    },
                }],
            },
            "right": {"kind": "IdentifierName", "identifier": {"text": "data"}},
        }]
        self.assertTrue(delay_calc._mux_branches_selfref(br_nested, "top.arr.data"))

        br_paren = [{
            "kind": "ElementSelectExpression",
            "left": {
                "kind": "ParenthesizedExpression",
                "expression": {"kind": "IdentifierName", "identifier": {"text": "top.zz"}},
            },
            "select": {"kind": "IntegerLiteralExpression", "literal": {"text": "0"}},
        }]
        self.assertTrue(delay_calc._mux_branches_selfref(br_paren, "top.zz"))

        br_mem = [{
            "kind": "ElementSelectExpression",
            "left": {
                "kind": "MemberAccessExpression",
                "expression": {
                    "kind": "IdentifierSelectName",
                    "identifier": {"text": "top.s"},
                    "selectors": [{
                        "kind": "ElementSelect",
                        "selector": {"kind": "IdentifierName", "identifier": {"text": "top.zz"}},
                    }],
                },
                "name": {"kind": "IdentifierName", "identifier": {"text": "arr"}},
            },
            "select": {"kind": "IntegerLiteralExpression", "literal": {"text": "0"}},
        }]
        self.assertTrue(delay_calc._mux_branches_selfref(br_mem, "top.zz"))

        br_lit_diff = [{
            "kind": "IdentifierSelectName",
            "identifier": {"text": "top.arr"},
            "selectors": [{
                "kind": "ElementSelect",
                "selector": {"kind": "IntegerLiteralExpression", "literal": {"text": "1"}},
            }],
        }]
        self.assertFalse(delay_calc._mux_branches_selfref(br_lit_diff, "top.arr[0]"))

        br_in = [{
            "kind": "ScopedName",
            "left": {
                "kind": "IdentifierSelectName",
                "identifier": {"text": "in_pkts"},
                "selectors": [{
                    "kind": "ElementSelect",
                    "selector": {"kind": "IntegerLiteralExpression", "literal": {"text": "0"}},
                }],
            },
            "right": {"kind": "IdentifierName", "identifier": {"text": "data"}},
        }]
        self.assertFalse(delay_calc._mux_branches_selfref(br_in, "top.data"))

        br_subtop = [{"kind": "IdentifierName", "identifier": {"text": "top.sub.top"}}]
        self.assertFalse(delay_calc._mux_branches_selfref(br_subtop, "top.sub.y"))

    def test_07_r2_verifier_regressions(self):
        if SRC not in sys.path:
            sys.path.insert(0, SRC)
        import delay_calc
        with tempfile.TemporaryDirectory() as td:
            # R2 BLOCKING #1: indexed overlap E2E (sub-element, whole-element, dynamic LHS).
            sv_idx_sub = _write_file(
                os.path.join(td, "r2_idx_sub.sv"),
                "module top(input [3:0][7:0] d, input [3:0] s, output logic [7:0] z);\n"
                "  logic [3:0][7:0] arr;\n"
                "  always_comb begin\n"
                "    arr = '0;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      if (s[i]) arr[0] = d[i]; else arr[0] = {7'd0, arr[0][0]};\n"
                "    end\n"
                "    z = arr[0];\n"
                "  end\n"
                "endmodule\n",
            )
            p_is, d_is = _run_lde_json([sv_idx_sub], "top")
            self.assertEqual(p_is.returncode, 0, p_is.stdout + p_is.stderr)
            self.assertTrue(
                any("(priority)" in op for op in _ep_ops(_paths_by_ep(d_is)["top.z"])),
                _ep_ops(_paths_by_ep(d_is)["top.z"]),
            )

            sv_idx_whole = _write_file(
                os.path.join(td, "r2_idx_whole.sv"),
                "module top(input [3:0] d, input [3:0] s, output logic z);\n"
                "  logic [3:0][7:0] arr;\n"
                "  always_comb begin\n"
                "    arr = '0;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      if (s[i]) arr[0][0] = d[i]; else arr[0][0] = ^arr[0];\n"
                "    end\n"
                "    z = arr[0][0];\n"
                "  end\n"
                "endmodule\n",
            )
            p_iw, d_iw = _run_lde_json([sv_idx_whole], "top")
            self.assertEqual(p_iw.returncode, 0, p_iw.stdout + p_iw.stderr)
            self.assertTrue(
                any("(priority)" in op for op in _ep_ops(_paths_by_ep(d_iw)["top.z"])),
                _ep_ops(_paths_by_ep(d_iw)["top.z"]),
            )

            sv_idx_dyn = _write_file(
                os.path.join(td, "r2_idx_dyn.sv"),
                "module top(input [3:0][7:0] d, input [3:0] s, input [1:0] idx, output logic [7:0] z);\n"
                "  logic [3:0][7:0] arr;\n"
                "  always_comb begin\n"
                "    arr = '0;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      if (s[i]) arr[idx] = d[i]; else arr[idx] = arr[0];\n"
                "    end\n"
                "    z = arr[idx];\n"
                "  end\n"
                "endmodule\n",
            )
            p_id, d_id = _run_lde_json([sv_idx_dyn], "top")
            self.assertEqual(p_id.returncode, 0, p_id.stdout + p_id.stderr)
            self.assertTrue(
                any("(priority)" in op for op in _ep_ops(_paths_by_ep(d_id)["top.arr[idx]"])),
                _ep_ops(_paths_by_ep(d_id)["top.arr[idx]"]),
            )

            # R2 BLOCKING #2: ScopedName.right selector self-ref E2E.
            sv_sc = _write_file(
                os.path.join(td, "r2_scoped_right.sv"),
                "module top(input [3:0][1:0] d, input [3:0] s, output logic [1:0] z);\n"
                "  struct packed { logic [3:0][1:0] arr; } s_reg;\n"
                "  logic [1:0] zz;\n"
                "  always_comb begin\n"
                "    s_reg.arr = {2'd3, 2'd2, 2'd1, 2'd0};\n"
                "    zz = 2'd0;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      if (s[i]) zz = d[i]; else zz = s_reg.arr[zz];\n"
                "    end\n"
                "    z = zz;\n"
                "  end\n"
                "endmodule\n",
            )
            p_sc, d_sc = _run_lde_json([sv_sc], "top")
            self.assertEqual(p_sc.returncode, 0, p_sc.stdout + p_sc.stderr)
            self.assertTrue(
                any("(priority)" in op for op in _ep_ops(_paths_by_ep(d_sc)["top.z"])),
                _ep_ops(_paths_by_ep(d_sc)["top.z"]),
            )

            # R2 BLOCKING #3: plain non-generate sibling keeps path top.u + compound collision.
            sv_plain = _write_file(
                os.path.join(td, "r2_plain_keep.sv"),
                "module xo(input logic [31:0] a, b, output logic [31:0] y); assign y = a ^ b; endmodule\n"
                "module ch #(parameter int W = 32)(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  assign y = a[W-1:0] * b[W-1:0];\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1);\n"
                "  xo u(.a(a), .b(b), .y(y0));\n"
                "  if (1) begin : G\n"
                "    ch #(.W(32)) u(.a(a), .b(b), .y(y1));\n"
                "  end\n"
                "endmodule\n",
            )
            pp, dp = _run_lde_json([sv_plain], "top")
            self.assertEqual(pp.returncode, 0, pp.stdout + pp.stderr)
            ep_p = _ep_delays(dp)
            self.assertAlmostEqual(ep_p["top.y0"], 1.6, places=2)
            self.assertAlmostEqual(ep_p["top.y1"], 20.0, places=2)
            # Verify via real cli/hierarchy traversal that plain `u` keeps path `top.u`.
            _spy_code = (
                "import json, sys\n"
                f"sys.path.insert(0, {SRC!r})\n"
                "import cli, hierarchy\n"
                "seen = []\n"
                "_orig = hierarchy.build_hybrid_hierarchy\n"
                "def _wrap(cur, mod, *args, **kw):\n"
                "    seen.append((cur, mod))\n"
                "    return _orig(cur, mod, *args, **kw)\n"
                "hierarchy.build_hybrid_hierarchy = _wrap\n"
                "cli.build_hybrid_hierarchy = _wrap\n"
                "sys.argv = ['lde.py', '--top', 'top', '--no-report', '--format', 'json', '-o', sys.argv[2], sys.argv[1]]\n"
                "cli.main()\n"
                "print('__PATHS__' + json.dumps(seen))\n"
            )
            _spy_out = os.path.join(td, "spy_out.json")
            _sp_p = subprocess.run([sys.executable, "-c", _spy_code, sv_plain, _spy_out], capture_output=True, text=True)
            self.assertEqual(_sp_p.returncode, 0, _sp_p.stdout + _sp_p.stderr)
            _pline = [ln for ln in _sp_p.stdout.splitlines() if ln.startswith("__PATHS__")][0]
            _p_seen = json.loads(_pline[len("__PATHS__"):])
            _xo_paths = {cp for cp, mn in _p_seen if mn == "xo"}
            self.assertEqual(_xo_paths, {"top.u"}, _p_seen)

            sv_comp = _write_file(
                os.path.join(td, "r2_compound_coll.sv"),
                "module mu(input logic [31:0] a, b, output logic [31:0] y); assign y = a * b; endmodule\n"
                "module ad(input logic [31:0] a, b, output logic [31:0] y); assign y = a + b; endmodule\n"
                "module w32(input logic [31:0] a, b, output logic [31:0] y); assign y = a ^ b; endmodule\n"
                "module top(input logic [31:0] a, b, output logic [31:0] y0, y1, y2, y3, y4, y5);\n"
                "  if (1) begin : \\a[0] \n"
                "    mu u(.a(a), .b(b), .y(y0));\n"
                "  end\n"
                "  w32 a_0___g0(.a(a), .b(b), .y(y1));\n"
                "  w32 a_0_(.a(a), .b(b), .y(y2));\n"
                "  w32 a_0___g1(.a(a), .b(b), .y(y3));\n"
                "  if (1) begin : H\n"
                "    w32 a_0_(.a(a), .b(b), .y(y4));\n"
                "  end\n"
                "  if (1) begin : K\n"
                "    ad u(.a(a), .b(b), .y(y5));\n"
                "  end\n"
                "endmodule\n",
            )
            pc, dc = _run_lde_json([sv_comp], "top")
            self.assertEqual(pc.returncode, 0, pc.stdout + pc.stderr)
            ep_c = _ep_delays(dc)
            self.assertAlmostEqual(ep_c["top.y0"], 20.0, places=2)
            self.assertAlmostEqual(ep_c["top.y1"], 1.6, places=2)
            self.assertAlmostEqual(ep_c["top.y2"], 1.6, places=2)
            self.assertAlmostEqual(ep_c["top.y3"], 1.6, places=2)
            self.assertAlmostEqual(ep_c["top.y4"], 1.6, places=2)
            self.assertAlmostEqual(ep_c["top.y5"], 10.0, places=2)
            _sp_c = subprocess.run([sys.executable, "-c", _spy_code, sv_comp, _spy_out], capture_output=True, text=True)
            self.assertEqual(_sp_c.returncode, 0, _sp_c.stdout + _sp_c.stderr)
            _cline = [ln for ln in _sp_c.stdout.splitlines() if ln.startswith("__PATHS__")][0]
            _c_seen = json.loads(_cline[len("__PATHS__"):])
            _paths_c = [cp for cp, _ in _c_seen if cp != "top"]
            self.assertEqual(len(_paths_c), len(set(_paths_c)), _paths_c)
            self.assertIn("top.a_0_", _paths_c)
            self.assertIn("top.a_0___g2.u", _paths_c)

            # R3 BLOCKING #1: nested escaped generate-label depth>=2 collision (forward, reversed, double-escaped).
            r3_coll_cases = [
                (
                    "r3_depth2_fwd.sv",
                    "module mu(input logic [31:0] a, x, output logic [31:0] y); assign y = a * x; endmodule\n"
                    "module ad(input logic [31:0] a, x, output logic [31:0] y); assign y = a + x; endmodule\n"
                    "module mid(input logic [31:0] a, x, output logic [31:0] y); ad c(.a(a), .x(x), .y(y)); endmodule\n"
                    "module top(input logic [31:0] a, x, output logic [31:0] y0, y1, y2, y3);\n"
                    "  if (1) begin : G\n"
                    "    mid b_0_(.a(a), .x(x), .y(y0));\n"
                    "    if (1) begin : \\b[0] \n"
                    "      mu c(.a(a), .x(x), .y(y1));\n"
                    "    end\n"
                    "  end\n"
                    "  if (1) begin : H\n"
                    "    ad b_0_(.a(a), .x(x), .y(y2));\n"
                    "  end\n"
                    "  if (1) begin : K\n"
                    "    ad c(.a(a), .x(x), .y(y3));\n"
                    "  end\n"
                    "endmodule\n",
                ),
                (
                    "r3_depth2_rev.sv",
                    "module mu(input logic [31:0] a, x, output logic [31:0] y); assign y = a * x; endmodule\n"
                    "module ad(input logic [31:0] a, x, output logic [31:0] y); assign y = a + x; endmodule\n"
                    "module mid(input logic [31:0] a, x, output logic [31:0] y); ad c(.a(a), .x(x), .y(y)); endmodule\n"
                    "module top(input logic [31:0] a, x, output logic [31:0] y0, y1, y2, y3);\n"
                    "  if (1) begin : G\n"
                    "    if (1) begin : \\b[0] \n"
                    "      mu c(.a(a), .x(x), .y(y1));\n"
                    "    end\n"
                    "    mid b_0_(.a(a), .x(x), .y(y0));\n"
                    "  end\n"
                    "  if (1) begin : K\n"
                    "    ad c(.a(a), .x(x), .y(y3));\n"
                    "  end\n"
                    "  if (1) begin : H\n"
                    "    ad b_0_(.a(a), .x(x), .y(y2));\n"
                    "  end\n"
                    "endmodule\n",
                ),
                (
                    "r3_depth2_dbl.sv",
                    "module mu(input logic [31:0] a, x, output logic [31:0] y); assign y = a * x; endmodule\n"
                    "module ad(input logic [31:0] a, x, output logic [31:0] y); assign y = a + x; endmodule\n"
                    "module mid(input logic [31:0] a, x, output logic [31:0] y); ad c(.a(a), .x(x), .y(y)); endmodule\n"
                    "module top(input logic [31:0] a, x, output logic [31:0] y0, y1, y2, y3);\n"
                    "  if (1) begin : \\a[0] \n"
                    "    mid b_0_(.a(a), .x(x), .y(y0));\n"
                    "    if (1) begin : \\b[0] \n"
                    "      mu c(.a(a), .x(x), .y(y1));\n"
                    "    end\n"
                    "  end\n"
                    "  if (1) begin : H\n"
                    "    ad b_0_(.a(a), .x(x), .y(y2));\n"
                    "  end\n"
                    "  if (1) begin : K\n"
                    "    ad c(.a(a), .x(x), .y(y3));\n"
                    "  end\n"
                    "endmodule\n",
                ),
            ]
            for fn_r3, src_r3 in r3_coll_cases:
                sv_r3 = _write_file(os.path.join(td, fn_r3), src_r3)
                pr3, dr3 = _run_lde_json([sv_r3], "top")
                self.assertEqual(pr3.returncode, 0, f"{fn_r3}: {pr3.stdout}{pr3.stderr}")
                ep_r3 = _ep_delays(dr3)
                self.assertAlmostEqual(ep_r3["top.y0"], 10.0, places=2, msg=fn_r3)
                self.assertAlmostEqual(ep_r3["top.y1"], 20.0, places=2, msg=fn_r3)
                self.assertAlmostEqual(ep_r3["top.y2"], 10.0, places=2, msg=fn_r3)
                self.assertAlmostEqual(ep_r3["top.y3"], 10.0, places=2, msg=fn_r3)
                _sp_r3 = subprocess.run([sys.executable, "-c", _spy_code, sv_r3, _spy_out], capture_output=True, text=True)
                self.assertEqual(_sp_r3.returncode, 0, _sp_r3.stdout + _sp_r3.stderr)
                _r3line = [ln for ln in _sp_r3.stdout.splitlines() if ln.startswith("__PATHS__")][0]
                _r3_seen = json.loads(_r3line[len("__PATHS__"):])
                _r3_paths = [cp for cp, _ in _r3_seen if cp != "top"]
                self.assertEqual(len(_r3_paths), len(set(_r3_paths)), f"{fn_r3}: {_r3_paths}")

            # R3 NOTE #4: E2E coverage for struct-array field sub/whole overlap and disjoint control.
            sv_fs_sub = _write_file(
                os.path.join(td, "r3_field_sub.sv"),
                "module top(input [3:0][7:0] d, input [3:0] s, output logic [7:0] z);\n"
                "  struct packed { logic [7:0] data; } arr [4];\n"
                "  always_comb begin\n"
                "    for (int j = 0; j < 4; j++) arr[j].data = 8'd0;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      if (s[i]) arr[0].data = d[i]; else arr[0].data = {7'd0, arr[0].data[0]};\n"
                "    end\n"
                "    z = arr[0].data;\n"
                "  end\n"
                "endmodule\n",
            )
            p_fs, d_fs = _run_lde_json([sv_fs_sub], "top")
            self.assertEqual(p_fs.returncode, 0, p_fs.stdout + p_fs.stderr)
            self.assertTrue(
                any("(priority)" in op for op in _ep_ops(_paths_by_ep(d_fs)["top.z"])),
                _ep_ops(_paths_by_ep(d_fs)["top.z"]),
            )

            sv_fs_ctrl = _write_file(
                os.path.join(td, "r3_field_ctrl.sv"),
                "module top(input [3:0][7:0] d, input [3:0] s, output logic [7:0] z);\n"
                "  struct packed { logic [7:0] data; } arr [4];\n"
                "  always_comb begin\n"
                "    for (int j = 0; j < 4; j++) arr[j].data = 8'd0;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      if (s[i]) arr[0].data = d[i]; else arr[0].data = {7'd0, arr[1].data[0]};\n"
                "    end\n"
                "    z = arr[0].data;\n"
                "  end\n"
                "endmodule\n",
            )
            p_fc, d_fc = _run_lde_json([sv_fs_ctrl], "top")
            self.assertEqual(p_fc.returncode, 0, p_fc.stdout + p_fc.stderr)
            self.assertTrue(
                any("(decoded)" in op for op in _ep_ops(_paths_by_ep(d_fc)["top.z"])),
                _ep_ops(_paths_by_ep(d_fc)["top.z"]),
            )

            sv_fs_whole = _write_file(
                os.path.join(td, "r3_field_whole.sv"),
                "module top(input [3:0] d, input [3:0] s, output logic z);\n"
                "  struct packed { logic [7:0] data; } arr [4];\n"
                "  always_comb begin\n"
                "    for (int j = 0; j < 4; j++) arr[j].data = 8'd0;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      if (s[i]) arr[0].data[0] = d[i]; else arr[0].data[0] = ^arr[0].data;\n"
                "    end\n"
                "    z = arr[0].data[0];\n"
                "  end\n"
                "endmodule\n",
            )
            p_fw, d_fw = _run_lde_json([sv_fs_whole], "top")
            self.assertEqual(p_fw.returncode, 0, p_fw.stdout + p_fw.stderr)
            self.assertTrue(
                any("(priority)" in op for op in _ep_ops(_paths_by_ep(d_fw)["top.z"])),
                _ep_ops(_paths_by_ep(d_fw)["top.z"]),
            )

            # R2 NOTE #5 & #6: non-decl for(j = k; ...), while body j = j + k, and else break (two-call GF(2)).
            sv_nd_for = _write_file(
                os.path.join(td, "r2_nondecl_for.sv"),
                "module top(input [7:0] d, input [7:0] k, input [7:0] m, output logic [7:0] y, z);\n"
                "  function automatic [7:0] f(input [7:0] dv, input [7:0] kv);\n"
                "    logic [7:0] r; int j; int w;\n"
                "    r = 8'd0; j = 0; w = 0;\n"
                "    while (w < kv) begin\n"
                "      for (j = kv; j < 8; j++) r = r + dv;\n"
                "      w = w + 1;\n"
                "    end\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(d, k);\n"
                "  assign z = f(d, k) ^ f(d, m);\n"
                "endmodule\n",
            )
            pnf, dnf = _run_lde_json([sv_nd_for], "top")
            self.assertEqual(pnf.returncode, 0, pnf.stdout + pnf.stderr)
            ep_nf = _ep_delays(dnf)
            self.assertGreater(ep_nf["top.y"], 0.0)
            self.assertGreater(ep_nf["top.z"], ep_nf["top.y"])

            sv_wb = _write_file(
                os.path.join(td, "r2_while_body_upd.sv"),
                "module top(input [7:0] d, input [7:0] k, input [7:0] m, output logic [7:0] y, z);\n"
                "  function automatic [7:0] f(input [7:0] dv, input [7:0] kv);\n"
                "    logic [7:0] r; int j;\n"
                "    r = 8'd0; j = 0;\n"
                "    while (j < 8) begin\n"
                "      r = r + dv;\n"
                "      j = j + kv;\n"
                "    end\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(d, k);\n"
                "  assign z = f(d, k) ^ f(d, m);\n"
                "endmodule\n",
            )
            pwb, dwb = _run_lde_json([sv_wb], "top")
            self.assertEqual(pwb.returncode, 0, pwb.stdout + pwb.stderr)
            ep_wb = _ep_delays(dwb)
            self.assertGreater(ep_wb["top.y"], 0.0)
            self.assertGreater(ep_wb["top.z"], ep_wb["top.y"])

            sv_wbc = _write_file(
                os.path.join(td, "r2_while_body_const.sv"),
                "module top(input [7:0] k, input [7:0] m, output logic [7:0] y, z);\n"
                "  function automatic [7:0] f(input [7:0] kv);\n"
                "    logic [7:0] r; int j;\n"
                "    r = 8'd0; j = 0;\n"
                "    while (j < 8) begin\n"
                "      r = 8'd1;\n"
                "      j = j + kv;\n"
                "    end\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(k);\n"
                "  assign z = f(k) ^ f(m);\n"
                "endmodule\n",
            )
            pwbc, dwbc = _run_lde_json([sv_wbc], "top")
            self.assertEqual(pwbc.returncode, 0, pwbc.stdout + pwbc.stderr)
            ep_wbc = _ep_delays(dwbc)
            self.assertGreater(ep_wbc["top.y"], 0.0)
            self.assertGreater(ep_wbc["top.z"], ep_wbc["top.y"])

            sv_eb = _write_file(
                os.path.join(td, "r2_else_break.sv"),
                "module top(input [7:0] d, input [7:0] k, input [7:0] m, output logic [7:0] y, z);\n"
                "  function automatic [7:0] f(input [7:0] dv, input [7:0] kv);\n"
                "    logic [7:0] r; int j;\n"
                "    r = 8'd0; j = 0;\n"
                "    while (j < 8) begin\n"
                "      if (kv != 8'd0) r = r + dv; else break;\n"
                "      j = j + 1;\n"
                "    end\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(d, k);\n"
                "  assign z = f(d, k) ^ f(d, m);\n"
                "endmodule\n",
            )
            peb, deb = _run_lde_json([sv_eb], "top")
            self.assertEqual(peb.returncode, 0, peb.stdout + peb.stderr)
            ep_eb = _ep_delays(deb)
            self.assertGreater(ep_eb["top.y"], 0.0)
            self.assertGreater(ep_eb["top.z"], ep_eb["top.y"])

            sv_ebc = _write_file(
                os.path.join(td, "r2_else_break_const.sv"),
                "module top(input [7:0] k, input [7:0] m, output logic [7:0] y, z);\n"
                "  function automatic [7:0] f(input [7:0] kv);\n"
                "    logic [7:0] r; int j;\n"
                "    r = 8'd0; j = 0;\n"
                "    while (j < 8) begin\n"
                "      if (kv != 8'd0) r = 8'd1; else break;\n"
                "      j = j + 1;\n"
                "    end\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(k);\n"
                "  assign z = f(k) ^ f(m);\n"
                "endmodule\n",
            )
            pebc, debc = _run_lde_json([sv_ebc], "top")
            self.assertEqual(pebc.returncode, 0, pebc.stdout + pebc.stderr)
            ep_ebc = _ep_delays(debc)
            self.assertGreater(ep_ebc["top.y"], 0.0)
            self.assertGreater(ep_ebc["top.z"], ep_ebc["top.y"])

        # R2 BLOCKING #1, #2, NOTE #1, NOTE #7a unit tests on _mux_branches_selfref.
        self.assertTrue(delay_calc._mux_branches_selfref(
            [{"kind": "IdentifierName", "identifier": {"text": "top.arr[0].data[0]"}}],
            "top.arr[0].data",
        ))
        self.assertFalse(delay_calc._mux_branches_selfref(
            [{"kind": "IdentifierName", "identifier": {"text": "top.arr[0][2]"}}],
            "top.arr[0][1]",
        ))
        self.assertTrue(delay_calc._mux_branches_selfref(
            [{"kind": "IdentifierName", "identifier": {"text": "top.gen[1].arr[0]"}}],
            "arr[0]",
        ))
        self.assertFalse(delay_calc._mux_branches_selfref(
            [{"kind": "IdentifierName", "identifier": {"text": "top.arr[0].data[0]"}}],
            "top.arr[1].data",
        ))
        self.assertTrue(delay_calc._mux_branches_selfref(
            [{
                "kind": "ScopedName",
                "left": {"kind": "IdentifierName", "identifier": {"text": "top.s_reg"}},
                "right": {
                    "kind": "IdentifierSelectName",
                    "identifier": {"text": "arr"},
                    "selectors": [{
                        "kind": "ElementSelect",
                        "selector": {"kind": "IdentifierName", "identifier": {"text": "top.zz"}},
                    }],
                },
            }],
            "top.zz",
        ))
        self.assertTrue(delay_calc._mux_branches_selfref(
            [{
                "kind": "ScopedName",
                "left": {"kind": "IdentifierName", "identifier": {"text": "top.s_reg"}},
                "right": {
                    "kind": "ScopedName",
                    "left": {
                        "kind": "IdentifierSelectName",
                        "identifier": {"text": "arr"},
                        "selectors": [{
                            "kind": "ElementSelect",
                            "selector": {"kind": "IdentifierName", "identifier": {"text": "top.zz"}},
                        }],
                    },
                    "right": {"kind": "IdentifierName", "identifier": {"text": "field"}},
                },
            }],
            "top.zz",
        ))
        self.assertFalse(delay_calc._mux_branches_selfref(
            [{
                "kind": "ScopedName",
                "left": {"kind": "IdentifierName", "identifier": {"text": "top.s_reg"}},
                "right": {"kind": "IdentifierName", "identifier": {"text": "zz"}},
            }],
            "top.zz",
        ))
        self.assertTrue(delay_calc._mux_branches_selfref(
            [{
                "kind": "ElementSelectExpression",
                "value": {"kind": "IdentifierName", "identifier": {"text": "top.zz"}},
                "select": {"kind": "IntegerLiteralExpression", "literal": {"text": "0"}},
            }],
            "top.zz",
        ))
        self.assertTrue(delay_calc._mux_branches_selfref(
            [{
                "kind": "ElementSelectExpression",
                "expr": {
                    "kind": "ParenthesizedExpression",
                    "expression": {"kind": "IdentifierName", "identifier": {"text": "top.zz"}},
                },
                "select": {"kind": "IntegerLiteralExpression", "literal": {"text": "0"}},
            }],
            "top.zz",
        ))
        self.assertFalse(delay_calc._mux_branches_selfref(
            [{"kind": "IdentifierName", "identifier": {"text": "in_pkts.top"}}],
            "top.sub.y",
        ))


if __name__ == "__main__":
    unittest.main()
