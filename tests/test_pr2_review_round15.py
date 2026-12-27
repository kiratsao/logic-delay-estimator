#!/usr/bin/env python3
"""PR #2 Round 15 review regression suite (KEEP-46..49, KEEP-44/45 residuals)."""

import json
import os
import resource
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")


def _run_lde_json(sv_files, top, extra_args=(), max_paths="100000", timeout_s=45):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r15_") as td:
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
        r0 = resource.getrusage(resource.RUSAGE_CHILDREN)
        proc = subprocess.run(
            cmd, cwd=ROOT, env=env, capture_output=True, text=True, timeout=timeout_s
        )
        r1 = resource.getrusage(resource.RUSAGE_CHILDREN)
        cpu_s = (r1.ru_utime - r0.ru_utime) + (r1.ru_stime - r0.ru_stime)
        data = None
        if os.path.isfile(out_j):
            with open(out_j, "r", encoding="utf-8") as fh:
                data = json.load(fh)
        return proc, data, cpu_s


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


class TestPr2ReviewRound15(unittest.TestCase):
    def test_keep46_template_slot_collision_reordered_args(self):
        with tempfile.TemporaryDirectory(prefix="lde_r15_k46_") as td:
            sv_2 = _write_file(
                os.path.join(td, "reord2.sv"),
                "module top(input logic [31:0] a, b, e, output logic [31:0] y, y1);\n"
                "  logic [31:0] m; assign m = a * b;\n"
                "  function automatic logic [31:0] g(input logic [31:0] p, q);\n"
                "    logic [31:0] r; r = p;\n"
                "    for (int i = 0; i < 4; i++) r = (r << 1) ^ (r & q);\n"
                "    return r;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, z);\n"
                "    logic [31:0] r; r = g(z, x);\n"
                "    for (int i = 0; i < 2; i++) r = r ^ (r << 3);\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y1 = f(e, b);\n"
                "  assign y = f(m, e);\n"
                "endmodule\n",
            )
            sv_2_ctrl = _write_file(
                os.path.join(td, "reord2_ctrl.sv"),
                "module top(input logic [31:0] a, b, e, output logic [31:0] y);\n"
                "  logic [31:0] m; assign m = a * b;\n"
                "  function automatic logic [31:0] g(input logic [31:0] p, q);\n"
                "    logic [31:0] r; r = p;\n"
                "    for (int i = 0; i < 4; i++) r = (r << 1) ^ (r & q);\n"
                "    return r;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, z);\n"
                "    logic [31:0] r; r = g(z, x);\n"
                "    for (int i = 0; i < 2; i++) r = r ^ (r << 3);\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(m, e);\n"
                "endmodule\n",
            )
            p2, d2, _ = _run_lde_json([sv_2], "top")
            pc, dc, _ = _run_lde_json([sv_2_ctrl], "top")
            self.assertEqual(p2.returncode, 0, (p2.stdout, p2.stderr))
            self.assertEqual(pc.returncode, 0, (pc.stdout, pc.stderr))
            self.assertAlmostEqual(_paths_by_ep(d2)["top.y"]["comb_fo4"], 33.6, places=1)
            self.assertAlmostEqual(
                _paths_by_ep(d2)["top.y"]["comb_fo4"],
                _paths_by_ep(dc)["top.y"]["comb_fo4"],
                places=2,
            )

            sv_3 = _write_file(
                os.path.join(td, "rot3.sv"),
                "module top(input logic [31:0] a, b, c, e, output logic [31:0] y, y1);\n"
                "  logic [31:0] m; assign m = a * b;\n"
                "  function automatic logic [31:0] g(input logic [31:0] p, q, s);\n"
                "    logic [31:0] r; r = p;\n"
                "    for (int i = 0; i < 4; i++) r = ((r << 1) ^ (r & q)) ^ s;\n"
                "    return r;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, z, w);\n"
                "    logic [31:0] r; r = g(w, x, z);\n"
                "    for (int i = 0; i < 2; i++) r = r ^ (r << 3);\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y1 = f(e, b, c);\n"
                "  assign y = f(m, e, c);\n"
                "endmodule\n",
            )
            sv_3_ctrl = _write_file(
                os.path.join(td, "rot3_ctrl.sv"),
                "module top(input logic [31:0] a, b, c, e, output logic [31:0] y);\n"
                "  logic [31:0] m; assign m = a * b;\n"
                "  function automatic logic [31:0] g(input logic [31:0] p, q, s);\n"
                "    logic [31:0] r; r = p;\n"
                "    for (int i = 0; i < 4; i++) r = ((r << 1) ^ (r & q)) ^ s;\n"
                "    return r;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, z, w);\n"
                "    logic [31:0] r; r = g(w, x, z);\n"
                "    for (int i = 0; i < 2; i++) r = r ^ (r << 3);\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(m, e, c);\n"
                "endmodule\n",
            )
            p3, d3, _ = _run_lde_json([sv_3], "top")
            p3c, d3c, _ = _run_lde_json([sv_3_ctrl], "top")
            self.assertEqual(p3.returncode, 0, (p3.stdout, p3.stderr))
            self.assertEqual(p3c.returncode, 0, (p3c.stdout, p3c.stderr))
            self.assertAlmostEqual(
                _paths_by_ep(d3)["top.y"]["comb_fo4"],
                _paths_by_ep(d3c)["top.y"]["comb_fo4"],
                places=2,
            )

            sv_gf = _write_file(
                os.path.join(td, "gf_mac.sv"),
                "module top(input logic [7:0] a, b, c, e, output logic [7:0] y, y1);\n"
                "  logic [7:0] m; assign m = a * b;\n"
                "  function automatic logic [7:0] gfmul(input logic [7:0] x, y);\n"
                "    logic [7:0] p, q; p = 8'h00; q = x;\n"
                "    for (int i = 0; i < 8; i++) begin\n"
                "      if (y[i]) p = p ^ q;\n"
                "      q = q[7] ? ({q[6:0], 1'b0} ^ 8'h1b) : {q[6:0], 1'b0};\n"
                "    end\n"
                "    return p;\n"
                "  endfunction\n"
                "  function automatic logic [7:0] mac(input logic [7:0] x, z, acc);\n"
                "    logic [7:0] t; t = gfmul(z, x);\n"
                "    for (int i = 0; i < 2; i++) t = t ^ acc;\n"
                "    return t;\n"
                "  endfunction\n"
                "  assign y1 = mac(e, b, c);\n"
                "  assign y = mac(m, e, c);\n"
                "endmodule\n",
            )
            sv_gf_ctrl = _write_file(
                os.path.join(td, "gf_mac_ctrl.sv"),
                "module top(input logic [7:0] a, b, c, e, output logic [7:0] y);\n"
                "  logic [7:0] m; assign m = a * b;\n"
                "  function automatic logic [7:0] gfmul(input logic [7:0] x, y);\n"
                "    logic [7:0] p, q; p = 8'h00; q = x;\n"
                "    for (int i = 0; i < 8; i++) begin\n"
                "      if (y[i]) p = p ^ q;\n"
                "      q = q[7] ? ({q[6:0], 1'b0} ^ 8'h1b) : {q[6:0], 1'b0};\n"
                "    end\n"
                "    return p;\n"
                "  endfunction\n"
                "  function automatic logic [7:0] mac(input logic [7:0] x, z, acc);\n"
                "    logic [7:0] t; t = gfmul(z, x);\n"
                "    for (int i = 0; i < 2; i++) t = t ^ acc;\n"
                "    return t;\n"
                "  endfunction\n"
                "  assign y = mac(m, e, c);\n"
                "endmodule\n",
            )
            pg, dg, _ = _run_lde_json([sv_gf], "top")
            pgc, dgc, _ = _run_lde_json([sv_gf_ctrl], "top")
            self.assertEqual(pg.returncode, 0, (pg.stdout, pg.stderr))
            self.assertEqual(pgc.returncode, 0, (pgc.stdout, pgc.stderr))
            self.assertAlmostEqual(
                _paths_by_ep(dg)["top.y"]["comb_fo4"],
                _paths_by_ep(dgc)["top.y"]["comb_fo4"],
                places=2,
            )

    def test_keep47_template_formal_width_and_signedness(self):
        with tempfile.TemporaryDirectory(prefix="lde_r15_k47_") as td:
            for op, exp in (("/", 128.0), ("*", 40.0)):
                sv = _write_file(
                    os.path.join(td, f"k47_{'div' if op == '/' else 'mul'}.sv"),
                    "module top(input logic signed [31:0] a, b, e, output logic signed [31:0] y0, y1);\n"
                    "  function automatic logic signed [31:0] f(input logic signed [15:0] x, input logic signed [15:0] z);\n"
                    "    logic signed [31:0] r;\n"
                    f"    r = x; for (int i = 0; i < 2; i++) r = r {op} z;\n"
                    "    return r;\n"
                    "  endfunction\n"
                    "  assign y0 = f(a, b);\n"
                    "  assign y1 = f(b, e);\n"
                    "endmodule\n",
                )
                proc, data, _ = _run_lde_json([sv], "top")
                self.assertEqual(proc.returncode, 0, (proc.stdout, proc.stderr))
                eps = _paths_by_ep(data)
                self.assertAlmostEqual(eps["top.y0"]["comb_fo4"], exp, places=1, msg=op)
                self.assertAlmostEqual(eps["top.y1"]["comb_fo4"], exp, places=1, msg=op)

            sv_mix = _write_file(
                os.path.join(td, "k47_mix.sv"),
                "module top(input logic signed [15:0] a16, b16, e16, input logic signed [31:0] a32, input logic signed [7:0] a8,\n"
                "           output logic signed [31:0] y16, y32, y8, y8b);\n"
                "  function automatic logic signed [31:0] f(input logic signed [15:0] x, input logic signed [15:0] z);\n"
                "    logic signed [31:0] r;\n"
                "    r = x; for (int i = 0; i < 2; i++) r = r / z;\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y16 = f(a16, b16);\n"
                "  assign y32 = f(a32, e16);\n"
                "  assign y8  = f(a8, b16);\n"
                "  assign y8b = f(a8, e16);\n"
                "endmodule\n",
            )
            pm, dm, _ = _run_lde_json([sv_mix], "top")
            self.assertEqual(pm.returncode, 0, (pm.stdout, pm.stderr))
            eps_m = _paths_by_ep(dm)
            for ep in ("top.y16", "top.y32", "top.y8", "top.y8b"):
                self.assertAlmostEqual(eps_m[ep]["comb_fo4"], 128.0, places=1, msg=ep)

            sv_a8 = _write_file(
                os.path.join(td, "k47_a8_first.sv"),
                "module top(input logic signed [7:0] a8, input logic signed [15:0] b16, e16,\n"
                "           output logic signed [31:0] y0, y1);\n"
                "  function automatic logic signed [31:0] f(input logic signed [15:0] x, input logic signed [15:0] z);\n"
                "    logic signed [31:0] r;\n"
                "    r = x; for (int i = 0; i < 2; i++) r = r / z;\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y0 = f(a8, b16);\n"
                "  assign y1 = f(a8, e16);\n"
                "endmodule\n",
            )
            p8, d8, _ = _run_lde_json([sv_a8], "top")
            self.assertEqual(p8.returncode, 0, (p8.stdout, p8.stderr))
            eps_8 = _paths_by_ep(d8)
            self.assertAlmostEqual(eps_8["top.y0"]["comb_fo4"], 128.0, places=1)
            self.assertAlmostEqual(eps_8["top.y1"]["comb_fo4"], 128.0, places=1)

            sv_sgn = _write_file(
                os.path.join(td, "k47_sgn.sv"),
                "module top(input logic [15:0] ua, ub, input logic signed [15:0] sa, sb,\n"
                "           output logic [15:0] uy0, uy1, output logic signed [15:0] sy0, sy1);\n"
                "  function automatic logic [15:0] fu(input logic [15:0] x);\n"
                "    logic [15:0] r; r = x;\n"
                "    for (int i = 0; i < 2; i++) r = r / 16'd4;\n"
                "    return r;\n"
                "  endfunction\n"
                "  function automatic logic signed [15:0] fs(input logic signed [15:0] x);\n"
                "    logic signed [15:0] r; r = x;\n"
                "    for (int i = 0; i < 2; i++) r = r / 16'sd4;\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign uy0 = fu(ua); assign uy1 = fu(ub);\n"
                "  assign sy0 = fs(sa); assign sy1 = fs(sb);\n"
                "endmodule\n",
            )
            ps, ds, _ = _run_lde_json([sv_sgn], "top")
            self.assertEqual(ps.returncode, 0, (ps.stdout, ps.stderr))
            eps_s = _paths_by_ep(ds)
            self.assertNotIn("top.uy0", eps_s)
            self.assertNotIn("top.uy1", eps_s)
            self.assertAlmostEqual(eps_s["top.sy0"]["comb_fo4"], 64.0, places=1)
            self.assertAlmostEqual(eps_s["top.sy1"]["comb_fo4"], 64.0, places=1)

    def test_keep48_priority_env_late_select(self):
        with tempfile.TemporaryDirectory(prefix="lde_r15_k48_") as td:
            for n, exp in ((16, 43.2), (24, 56.8)):
                sv = _write_file(
                    os.path.join(td, f"k48_{n}.sv"),
                    f"module top(input logic [15:0] a, b, input logic [{n - 1}:0] e, output logic [7:0] y);\n"
                    "  logic [31:0] m; assign m = a * b;\n"
                    f"  logic [{n - 1}:0] c; assign c = {{e[{n - 1}:1], m[17]}};\n"
                    f"  function automatic logic [7:0] f(input logic [{n - 1}:0] x);\n"
                    "    logic [7:0] r; r = 0;\n"
                    f"    for (int i = 0; i < {n}; i++) if (x[i]) r = i;\n"
                    "    return r;\n"
                    "  endfunction\n"
                    "  assign y = f(c);\n"
                    "endmodule\n",
                )
                wires = ["logic [7:0] r_init; assign r_init = 0;"]
                prev = "r_init"
                for k in range(n):
                    nxt = f"r_{k}"
                    wires.append(f"logic [7:0] {nxt}; assign {nxt} = c[{k}] ? 8'd{k} : {prev};")
                    prev = nxt
                sv_ctrl = _write_file(
                    os.path.join(td, f"k48_{n}_ctrl.sv"),
                    f"module top(input logic [15:0] a, b, input logic [{n - 1}:0] e, output logic [7:0] y);\n"
                    "  logic [31:0] m; assign m = a * b;\n"
                    f"  logic [{n - 1}:0] c; assign c = {{e[{n - 1}:1], m[17]}};\n"
                    "  " + "\n  ".join(wires) + f"\n  assign y = {prev};\nendmodule\n",
                )
                p, d, _ = _run_lde_json([sv], "top")
                pc, dc, _ = _run_lde_json([sv_ctrl], "top")
                self.assertEqual(p.returncode, 0, (p.stdout, p.stderr))
                self.assertEqual(pc.returncode, 0, (pc.stdout, pc.stderr))
                self.assertAlmostEqual(_paths_by_ep(d)["top.y"]["comb_fo4"], exp, places=1, msg=n)
                self.assertAlmostEqual(
                    _paths_by_ep(d)["top.y"]["comb_fo4"],
                    _paths_by_ep(dc)["top.y"]["comb_fo4"],
                    places=2,
                    msg=n,
                )

            for n, exp in ((64, 108.8), (96, 163.2)):
                sv_k42 = _write_file(
                    os.path.join(td, f"k42_{n}.sv"),
                    f"module top(input logic [{n - 1}:0] s, input logic [7:0] d, output logic [7:0] y);\n"
                    f"  function automatic logic [7:0] f(input logic [{n - 1}:0] s, input logic [7:0] d);\n"
                    "    logic [7:0] r; r = d;\n"
                    f"    for (int i = 0; i < {n}; i++) if (s[i]) r = i;\n"
                    "    return r;\n"
                    "  endfunction\n"
                    "  assign y = f(s, d);\n"
                    "endmodule\n",
                )
                p42, d42, _ = _run_lde_json([sv_k42], "top")
                self.assertEqual(p42.returncode, 0, (p42.stdout, p42.stderr))
                self.assertAlmostEqual(_paths_by_ep(d42)["top.y"]["comb_fo4"], exp, places=1, msg=n)

    def test_keep49_bounded_while_dowhile_repeat_and_unbounded_warn(self):
        cases = [
            (
                "while_v",
                63.2,
                False,
                "module top(input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0;\n"
                "    while (i < 8) begin v = c ^ m[i*8+:8]; c = v[7] ? ({v[6:0],1'b0}^8'h1d) : {v[6:0],1'b0}; i = i + 1; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "while_1assign_inline",
                63.2,
                False,
                "module top(input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0;\n"
                "    while (i < 8) begin\n"
                "      c = (c[7] ^ m[i*8+7]) ? ({c[6:0] ^ m[i*8+:7], 1'b0} ^ 8'h1d) : {c[6:0] ^ m[i*8+:7], 1'b0};\n"
                "      i = i + 1;\n"
                "    end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "while_2assign",
                63.2,
                False,
                "module top(input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0;\n"
                "    while (i < 8) begin c = c ^ m[i*8+:8]; c = c[7] ? ({c[6:0],1'b0}^8'h1d) : {c[6:0],1'b0}; i = i + 1; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "while_2assign_if",
                63.2,
                False,
                "module top(input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0;\n"
                "    while (i < 8) begin\n"
                "      c = c ^ m[i*8+:8];\n"
                "      if (c[7]) c = {c[6:0],1'b0}^8'h1d; else c = {c[6:0],1'b0};\n"
                "      i = i + 1;\n"
                "    end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "while_3_c_xor_m",
                50.4,
                False,
                "module top(input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0;\n"
                "    while (i < 8) begin\n"
                "      c = c[7] ? ({c[6:0], 1'b0} ^ 8'h1d) : ({c[6:0], 1'b0} ^ m[i*8+:8]);\n"
                "      i = i + 1;\n"
                "    end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "while_block_local",
                63.2,
                False,
                "module top(input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v;\n"
                "  always_comb begin\n"
                "    int i = 0;\n"
                "    c = d;\n"
                "    while (i < 8) begin v = c ^ m[i*8+:8]; c = v[7] ? ({v[6:0],1'b0}^8'h1d) : {v[6:0],1'b0}; i = i + 1; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "while_N_gt_i",
                63.2,
                None,
                "module top(input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                "  parameter int N = 8;\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0;\n"
                "    while (N > i) begin v = c ^ m[i*8+:8]; c = v[7] ? ({v[6:0],1'b0}^8'h1d) : {v[6:0],1'b0}; i = i + 1; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "while_seq2",
                63.2,
                False,
                "module top(input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0;\n"
                "    while (i < 4) begin v = c ^ m[i*8+:8]; c = v[7] ? ({v[6:0],1'b0}^8'h1d) : {v[6:0],1'b0}; i = i + 1; end\n"
                "    while (i < 8) begin v = c ^ m[i*8+:8]; c = v[7] ? ({v[6:0],1'b0}^8'h1d) : {v[6:0],1'b0}; i = i + 1; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "do_while",
                63.2,
                False,
                "module top(input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [7:0] c, v; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0;\n"
                "    do begin v = c ^ m[i*8+:8]; c = v[7] ? ({v[6:0],1'b0}^8'h1d) : {v[6:0],1'b0}; i = i + 1; end while (i < 8);\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "repeat_8",
                60.8,
                False,
                "module top(input logic [7:0] a, b, output logic [7:0] y);\n"
                "  logic [7:0] c;\n"
                "  always_comb begin\n"
                "    c = a;\n"
                "    repeat (8) c = (c ^ b) + 8'd1;\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
            (
                "while_prio16",
                43.2,
                False,
                "module top(input logic [15:0] a, b, e, output logic [7:0] y);\n"
                "  logic [31:0] m; assign m = a * b;\n"
                "  logic [15:0] c; assign c = {e[15:1], m[17]};\n"
                "  logic [7:0] r; int i;\n"
                "  always_comb begin\n"
                "    r = 0; i = 0;\n"
                "    while (i < 16) begin if (c[i]) r = i; i = i + 1; end\n"
                "  end\n"
                "  assign y = r;\n"
                "endmodule\n",
            ),
            (
                "while_unbounded",
                25.1,
                True,
                "module top(input logic [7:0] d, k, output logic [7:0] y);\n"
                "  logic [7:0] c; int i;\n"
                "  always_comb begin\n"
                "    c = d; i = 0;\n"
                "    while (i < k) begin c = c ^ 8'h1d; i = i + 1; end\n"
                "  end\n"
                "  assign y = c;\n"
                "endmodule\n",
            ),
        ]
        with tempfile.TemporaryDirectory(prefix="lde_r15_k49_") as td:
            for name, exp, expect_warn, src in cases:
                sv = _write_file(os.path.join(td, f"{name}.sv"), src)
                proc, data, _ = _run_lde_json([sv], "top")
                self.assertEqual(proc.returncode, 0, (name, proc.stdout, proc.stderr))
                eps = _paths_by_ep(data)
                self.assertIn("top.y", eps, name)
                self.assertAlmostEqual(eps["top.y"]["comb_fo4"], exp, places=1, msg=name)
                if expect_warn is not None:
                    log = proc.stdout + proc.stderr
                    has_warn = any("while" in ln.lower() and "unresolved" in ln.lower() for ln in log.splitlines())
                    self.assertEqual(has_warn, expect_warn, (name, log))

    def test_keep44_residuals_packed_struct_array_and_cu_param(self):
        with tempfile.TemporaryDirectory(prefix="lde_r15_k44_") as td:
            sv_td = _write_file(
                os.path.join(td, "k44_arr_td.sv"),
                "typedef struct packed { logic [3:0] a; logic [3:0] b; } i_t;\n"
                "typedef i_t [3:0] t_t;\n"
                "module top(input logic [31:0] s, input logic [2:0] k, output logic [31:0] y, output logic y0);\n"
                "  function automatic logic [31:0] f(input logic [31:0] s, input logic [2:0] k);\n"
                "    t_t r;\n"
                "    r[3].a = s[31:28]; r[3].b = s[27:24]; r[2].a = s[23:20]; r[2].b = s[19:16];\n"
                "    r[1].a = s[15:12]; r[1].b = s[11:8];  r[0].a = s[7:4];   r[0].b = s[3:0];\n"
                "    return r << k;\n"
                "  endfunction\n"
                "  function automatic logic g(input logic [31:0] s);\n"
                "    t_t r;\n"
                "    r[3].a = s[31:28]; r[3].b = s[27:24]; r[2].a = s[23:20]; r[2].b = s[19:16];\n"
                "    r[1].a = s[15:12]; r[1].b = s[11:8];  r[0].a = s[7:4];   r[0].b = s[3:0];\n"
                "    return ^r;\n"
                "  endfunction\n"
                "  assign y = f(s, k);\n"
                "  assign y0 = g(s);\n"
                "endmodule\n",
            )
            sv_dir = _write_file(
                os.path.join(td, "k44_arr_dir.sv"),
                "typedef struct packed { logic [3:0] a; logic [3:0] b; } i_t;\n"
                "module top(input logic [31:0] s, input logic [2:0] k, output logic [31:0] y, output logic y0);\n"
                "  function automatic logic [31:0] f(input logic [31:0] s, input logic [2:0] k);\n"
                "    i_t [3:0] r;\n"
                "    r[3].a = s[31:28]; r[3].b = s[27:24]; r[2].a = s[23:20]; r[2].b = s[19:16];\n"
                "    r[1].a = s[15:12]; r[1].b = s[11:8];  r[0].a = s[7:4];   r[0].b = s[3:0];\n"
                "    return r << k;\n"
                "  endfunction\n"
                "  function automatic logic g(input logic [31:0] s);\n"
                "    i_t [3:0] r;\n"
                "    r[3].a = s[31:28]; r[3].b = s[27:24]; r[2].a = s[23:20]; r[2].b = s[19:16];\n"
                "    r[1].a = s[15:12]; r[1].b = s[11:8];  r[0].a = s[7:4];   r[0].b = s[3:0];\n"
                "    return ^r;\n"
                "  endfunction\n"
                "  assign y = f(s, k);\n"
                "  assign y0 = g(s);\n"
                "endmodule\n",
            )
            sv_inl = _write_file(
                os.path.join(td, "k44_arr_inl.sv"),
                "module top(input logic [31:0] s, input logic [2:0] k, output logic [31:0] y, output logic y0);\n"
                "  function automatic logic [31:0] f(input logic [31:0] s, input logic [2:0] k);\n"
                "    struct packed { logic [3:0] a; logic [3:0] b; } [3:0] r;\n"
                "    r[3].a = s[31:28]; r[3].b = s[27:24]; r[2].a = s[23:20]; r[2].b = s[19:16];\n"
                "    r[1].a = s[15:12]; r[1].b = s[11:8];  r[0].a = s[7:4];   r[0].b = s[3:0];\n"
                "    return r << k;\n"
                "  endfunction\n"
                "  function automatic logic g(input logic [31:0] s);\n"
                "    struct packed { logic [3:0] a; logic [3:0] b; } [3:0] r;\n"
                "    r[3].a = s[31:28]; r[3].b = s[27:24]; r[2].a = s[23:20]; r[2].b = s[19:16];\n"
                "    r[1].a = s[15:12]; r[1].b = s[11:8];  r[0].a = s[7:4];   r[0].b = s[3:0];\n"
                "    return ^r;\n"
                "  endfunction\n"
                "  assign y = f(s, k);\n"
                "  assign y0 = g(s);\n"
                "endmodule\n",
            )
            for sv in (sv_td, sv_dir, sv_inl):
                proc, data, _ = _run_lde_json([sv], "top")
                self.assertEqual(proc.returncode, 0, (sv, proc.stdout, proc.stderr))
                eps = _paths_by_ep(data)
                self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 8.5, places=1, msg=sv)
                self.assertAlmostEqual(eps["top.y0"]["comb_fo4"], 7.5, places=1, msg=sv)

            sv_cu = _write_file(
                os.path.join(td, "k44_cu_param.sv"),
                "parameter int PW = 20;\n"
                "typedef struct packed { logic [PW-1:0] a; logic [PW-1:0] b; } t_t;\n"
                "module top(input logic [39:0] s, input logic [2:0] k, output logic [39:0] y);\n"
                "  function automatic logic [39:0] f(input logic [39:0] s, input logic [2:0] k);\n"
                "    t_t r; r.a = s[39:20]; r.b = s[19:0];\n"
                "    return r << k;\n"
                "  endfunction\n"
                "  assign y = f(s, k);\n"
                "endmodule\n",
            )
            pc, dc, _ = _run_lde_json([sv_cu], "top")
            self.assertEqual(pc.returncode, 0, (pc.stdout, pc.stderr))
            self.assertAlmostEqual(_paths_by_ep(dc)["top.y"]["comb_fo4"], 10.2, places=1)

            sv_lp = _write_file(
                os.path.join(td, "k44_cu_localparam.sv"),
                "parameter int WN = 16;\n"
                "localparam int DW = WN + $clog2(WN);\n"
                "typedef struct packed { logic [DW-1:0] a; logic [DW-1:0] b; } t_t;\n"
                "module top(input logic [39:0] s, input logic [2:0] k, output logic [39:0] y);\n"
                "  function automatic logic [39:0] f(input logic [39:0] s, input logic [2:0] k);\n"
                "    t_t r; r.a = s[39:20]; r.b = s[19:0];\n"
                "    return r << k;\n"
                "  endfunction\n"
                "  assign y = f(s, k);\n"
                "endmodule\n",
            )
            pl, dl, _ = _run_lde_json([sv_lp], "top")
            self.assertEqual(pl.returncode, 0, (pl.stdout, pl.stderr))
            self.assertAlmostEqual(_paths_by_ep(dl)["top.y"]["comb_fo4"], 10.2, places=1)

            pkg_tpl = (
                "package p;\n"
                "  parameter int PW = {pkg_pw};\n"
                "  typedef struct packed {{ logic [PW-1:0] a; logic [PW-1:0] b; }} pt_t;\n"
                "endpackage\n"
            )
            cu_tpl = (
                "parameter int PW = {cu_pw};\n"
                "typedef struct packed {{ logic [PW-1:0] a; logic [PW-1:0] b; }} cu_t;\n"
            )
            mod_tpl = (
                "module top(input logic [{max_w}:0] s, input logic [2:0] k,\n"
                "           output logic [{pkg_w}:0] y_pkg, output logic [{cu_w}:0] y_cu);\n"
                "  function automatic logic [{pkg_w}:0] fp(input logic [{pkg_w}:0] s, input logic [2:0] k);\n"
                "    p::pt_t r; r.a = s[{pkg_w}:{pkg_pw}]; r.b = s[{pkg_m1}:0];\n"
                "    return r << k;\n"
                "  endfunction\n"
                "  function automatic logic [{cu_w}:0] fc(input logic [{cu_w}:0] s, input logic [2:0] k);\n"
                "    cu_t r; r.a = s[{cu_w}:{cu_pw}]; r.b = s[{cu_m1}:0];\n"
                "    return r << k;\n"
                "  endfunction\n"
                "  assign y_pkg = fp(s[{pkg_w}:0], k);\n"
                "  assign y_cu = fc(s[{cu_w}:0], k);\n"
                "endmodule\n"
            )
            shadow_cases = (
                ("cu20_pkg4_pkg_first", 4, 20, True, 5.1, 10.2),
                ("cu20_pkg4_cu_first", 4, 20, False, 5.1, 10.2),
                ("cu4_pkg20_pkg_first", 20, 4, True, 10.2, 5.1),
            )
            for nm, pkg_pw, cu_pw, pkg_first, exp_pkg, exp_cu in shadow_cases:
                p_src = pkg_tpl.format(pkg_pw=pkg_pw)
                c_src = cu_tpl.format(cu_pw=cu_pw)
                m_src = mod_tpl.format(
                    max_w=max(pkg_pw, cu_pw) * 2 - 1,
                    pkg_w=pkg_pw * 2 - 1,
                    pkg_pw=pkg_pw,
                    pkg_m1=pkg_pw - 1,
                    cu_w=cu_pw * 2 - 1,
                    cu_pw=cu_pw,
                    cu_m1=cu_pw - 1,
                )
                body = (p_src + c_src + m_src) if pkg_first else (c_src + p_src + m_src)
                sv_sh = _write_file(os.path.join(td, f"{nm}.sv"), body)
                psh, dsh, _ = _run_lde_json([sv_sh], "top")
                self.assertEqual(psh.returncode, 0, (nm, psh.stdout, psh.stderr))
                eps_sh = _paths_by_ep(dsh)
                self.assertAlmostEqual(eps_sh["top.y_pkg"]["comb_fo4"], exp_pkg, places=1, msg=nm)
                self.assertAlmostEqual(eps_sh["top.y_cu"]["comb_fo4"], exp_cu, places=1, msg=nm)

            sv_lp_sh = _write_file(
                os.path.join(td, "cu_clog2_localparam_pkg_shadow.sv"),
                "package p;\n"
                "  parameter int DW = 4;\n"
                "endpackage\n"
                "parameter int WN = 16;\n"
                "localparam int DW = WN + $clog2(WN);\n"
                "typedef struct packed { logic [DW-1:0] a; logic [DW-1:0] b; } cu_t;\n"
                "module top(input logic [39:0] s, input logic [2:0] k, output logic [39:0] y_cu);\n"
                "  function automatic logic [39:0] fc(input logic [39:0] s, input logic [2:0] k);\n"
                "    cu_t r; r.a = s[39:20]; r.b = s[19:0];\n"
                "    return r << k;\n"
                "  endfunction\n"
                "  assign y_cu = fc(s, k);\n"
                "endmodule\n",
            )
            plsh, dlsh, _ = _run_lde_json([sv_lp_sh], "top")
            self.assertEqual(plsh.returncode, 0, (plsh.stdout, plsh.stderr))
            self.assertAlmostEqual(_paths_by_ep(dlsh)["top.y_cu"]["comb_fo4"], 10.2, places=1)

            mf_pkg = (
                "package p;\n"
                "  parameter int PW = {pkg_pw};\n"
                "  typedef struct packed {{ logic [PW-1:0] a; logic [PW-1:0] b; }} pt_t;\n"
                "endpackage\n"
            )
            mf_cu = (
                "parameter int PW = {cu_pw};\n"
                "parameter int CW = 16;\n"
            )
            mf_mod = (
                "module top{hdr_imp}(input logic [{max_w}:0] s, input logic [2:0] k,\n"
                "           output logic [{pkg_w}:0] y_pkg, output logic [{m_w}:0] y_mcol,\n"
                "           output logic [{m_w}:0] y_fcol, output logic [31:0] y_mnc, output logic [31:0] y_fnc);\n"
                "{body_imp}"
                "  typedef struct packed {{ logic [PW-1:0] a; logic [PW-1:0] b; }} mcol_t;\n"
                "  typedef struct packed {{ logic [CW-1:0] a; logic [CW-1:0] b; }} mnc_t;\n"
                "  function automatic logic [{pkg_w}:0] fp(input logic [{pkg_w}:0] s, input logic [2:0] k);\n"
                "    p::pt_t r; r.a = s[{pkg_w}:{pkg_pw}]; r.b = s[{pkg_m1}:0]; return r << k;\n"
                "  endfunction\n"
                "  function automatic logic [{m_w}:0] fmcol(input logic [{m_w}:0] s, input logic [2:0] k);\n"
                "    mcol_t r; r.a = s[{m_w}:{m_pw}]; r.b = s[{m_m1}:0]; return r << k;\n"
                "  endfunction\n"
                "  function automatic logic [{m_w}:0] ffcol(input logic [{m_w}:0] s, input logic [2:0] k);\n"
                "    typedef struct packed {{ logic [PW-1:0] a; logic [PW-1:0] b; }} fcol_t;\n"
                "    fcol_t r; r.a = s[{m_w}:{m_pw}]; r.b = s[{m_m1}:0]; return r << k;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] fmnc(input logic [31:0] s, input logic [2:0] k);\n"
                "    mnc_t r; r.a = s[31:16]; r.b = s[15:0]; return r << k;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] ffnc(input logic [31:0] s, input logic [2:0] k);\n"
                "    typedef struct packed {{ logic [CW-1:0] a; logic [CW-1:0] b; }} fnc_t;\n"
                "    fnc_t r; r.a = s[31:16]; r.b = s[15:0]; return r << k;\n"
                "  endfunction\n"
                "  assign y_pkg = fp(s[{pkg_w}:0], k);\n"
                "  assign y_mcol = fmcol(s[{m_w}:0], k);\n"
                "  assign y_fcol = ffcol(s[{m_w}:0], k);\n"
                "  assign y_mnc = fmnc(s[31:0], k);\n"
                "  assign y_fnc = ffnc(s[31:0], k);\n"
                "endmodule\n"
            )
            mod_cases = (
                ("mf_noimp_pkg4_cu20_pfirst", 4, 20, "", "", True, 5.1, 10.2),
                ("mf_noimp_pkg4_cu20_cfirst", 4, 20, "", "", False, 5.1, 10.2),
                ("mf_noimp_pkg20_cu4_pfirst", 20, 4, "", "", True, 10.2, 5.1),
                ("mf_hdr_star", 4, 20, " import p::*;", "", True, 5.1, 5.1),
                ("mf_hdr_expl", 4, 20, " import p::PW;", "", True, 5.1, 5.1),
                ("mf_body_star", 4, 20, "", "  import p::*;\n", True, 5.1, 5.1),
                ("mf_body_expl", 4, 20, "", "  import p::PW;\n", True, 5.1, 5.1),
            )
            for nm, pkg_pw, cu_pw, hdr_imp, body_imp, pkg_first, exp_pkg, exp_m in mod_cases:
                has_imp = bool(hdr_imp or body_imp)
                m_pw = pkg_pw if has_imp else cu_pw
                p_s = mf_pkg.format(pkg_pw=pkg_pw)
                c_s = mf_cu.format(cu_pw=cu_pw)
                m_s = mf_mod.format(
                    hdr_imp=hdr_imp,
                    body_imp=body_imp,
                    max_w=max(pkg_pw, cu_pw, 16) * 2 - 1,
                    pkg_w=pkg_pw * 2 - 1,
                    pkg_pw=pkg_pw,
                    pkg_m1=pkg_pw - 1,
                    m_w=m_pw * 2 - 1,
                    m_pw=m_pw,
                    m_m1=m_pw - 1,
                )
                sv_mc = _write_file(os.path.join(td, f"{nm}.sv"), (p_s + c_s + m_s) if pkg_first else (c_s + p_s + m_s))
                pmc, dmc, _ = _run_lde_json([sv_mc], "top")
                self.assertEqual(pmc.returncode, 0, (nm, pmc.stdout, pmc.stderr))
                eps_mc = _paths_by_ep(dmc)
                self.assertAlmostEqual(eps_mc["top.y_pkg"]["comb_fo4"], exp_pkg, places=1, msg=nm)
                self.assertAlmostEqual(eps_mc["top.y_mcol"]["comb_fo4"], exp_m, places=1, msg=nm)
                self.assertAlmostEqual(eps_mc["top.y_fcol"]["comb_fo4"], exp_m, places=1, msg=nm)
                self.assertAlmostEqual(eps_mc["top.y_mnc"]["comb_fo4"], 8.5, places=1, msg=nm)
                self.assertAlmostEqual(eps_mc["top.y_fnc"]["comb_fo4"], 8.5, places=1, msg=nm)

            f_other = _write_file(
                os.path.join(td, "other_pkg.sv"),
                "package other_pkg;\n  parameter int PW = 4;\nendpackage\n",
            )
            f_top_cu = _write_file(
                os.path.join(td, "top_cu.sv"),
                "parameter int PW = 20;\n"
                "module top(input logic [39:0] s, input logic [2:0] k, output logic [39:0] y_mod, output logic [39:0] y_fn);\n"
                "  typedef struct packed { logic [PW-1:0] a; logic [PW-1:0] b; } mt_t;\n"
                "  function automatic logic [39:0] fm(input logic [39:0] s, input logic [2:0] k);\n"
                "    mt_t r; r.a = s[39:20]; r.b = s[19:0]; return r << k;\n"
                "  endfunction\n"
                "  function automatic logic [39:0] ff(input logic [39:0] s, input logic [2:0] k);\n"
                "    typedef struct packed { logic [PW-1:0] a; logic [PW-1:0] b; } ft_t;\n"
                "    ft_t r; r.a = s[39:20]; r.b = s[19:0]; return r << k;\n"
                "  endfunction\n"
                "  assign y_mod = fm(s, k);\n"
                "  assign y_fn = ff(s, k);\n"
                "endmodule\n",
            )
            for tag, flist in (("pkg_then_top", [f_other, f_top_cu]), ("top_then_pkg", [f_top_cu, f_other])):
                pmf, dmf, _ = _run_lde_json(flist, "top")
                self.assertEqual(pmf.returncode, 0, (tag, pmf.stdout, pmf.stderr))
                eps_mf = _paths_by_ep(dmf)
                self.assertAlmostEqual(eps_mf["top.y_mod"]["comb_fo4"], 10.2, places=1, msg=tag)
                self.assertAlmostEqual(eps_mf["top.y_fn"]["comb_fo4"], 10.2, places=1, msg=tag)

            r3_cases = (
                (
                    "1g7_mod_lit_shadow",
                    8.5,
                    "package p; parameter int PW = 4; endpackage\n"
                    "parameter int PW = 20;\n"
                    "module top(input logic [31:0] s, input logic [2:0] k, output logic [31:0] y);\n"
                    "  localparam int PW = 16;\n"
                    "  typedef struct packed { logic [PW-1:0] a; logic [PW-1:0] b; } ml_t;\n"
                    "  function automatic logic [31:0] fm(input logic [31:0] s, input logic [2:0] k);\n"
                    "    ml_t r; r.a = s[31:16]; r.b = s[15:0]; return r << k;\n"
                    "  endfunction\n"
                    "  assign y = fm(s, k);\n"
                    "endmodule\n",
                ),
                (
                    "1g2_pkg_lpw_shadow",
                    10.2,
                    "package p; parameter int LPW = 4; endpackage\n"
                    "parameter int PW = 20;\n"
                    "module top(input logic [39:0] s, input logic [2:0] k, output logic [39:0] y);\n"
                    "  localparam int LPW = PW;\n"
                    "  typedef struct packed { logic [LPW-1:0] a; logic [LPW-1:0] b; } ml_t;\n"
                    "  function automatic logic [39:0] fm(input logic [39:0] s, input logic [2:0] k);\n"
                    "    ml_t r; r.a = s[39:20]; r.b = s[19:0]; return r << k;\n"
                    "  endfunction\n"
                    "  assign y = fm(s, k);\n"
                    "endmodule\n",
                ),
                (
                    "1g3_mod_clog2_pkg_shadow",
                    10.2,
                    "package p; parameter int PW = 4; endpackage\n"
                    "parameter int PW = 20;\n"
                    "parameter int WN = 16;\n"
                    "module top(input logic [39:0] s, input logic [2:0] k, output logic [39:0] y);\n"
                    "  localparam int PW = WN + $clog2(WN);\n"
                    "  typedef struct packed { logic [PW-1:0] a; logic [PW-1:0] b; } ml_t;\n"
                    "  function automatic logic [39:0] fm(input logic [39:0] s, input logic [2:0] k);\n"
                    "    ml_t r; r.a = s[39:20]; r.b = s[19:0]; return r << k;\n"
                    "  endfunction\n"
                    "  assign y = fm(s, k);\n"
                    "endmodule\n",
                ),
                (
                    "1g5_nocu_mod_clog2_pkg_shadow",
                    10.2,
                    "package p; parameter int PW = 4; endpackage\n"
                    "module top(input logic [39:0] s, input logic [2:0] k, output logic [39:0] y);\n"
                    "  localparam int PW = 16 + $clog2(16);\n"
                    "  typedef struct packed { logic [PW-1:0] a; logic [PW-1:0] b; } ml_t;\n"
                    "  function automatic logic [39:0] fm(input logic [39:0] s, input logic [2:0] k);\n"
                    "    ml_t r; r.a = s[39:20]; r.b = s[19:0]; return r << k;\n"
                    "  endfunction\n"
                    "  assign y = fm(s, k);\n"
                    "endmodule\n",
                ),
                (
                    "mod_lp_lit_nocu_pkg",
                    8.5,
                    "package p; parameter int PW = 4; endpackage\n"
                    "module top(input logic [31:0] s, input logic [2:0] k, output logic [31:0] y);\n"
                    "  localparam int PW = 16;\n"
                    "  typedef struct packed { logic [PW-1:0] a; logic [PW-1:0] b; } ml_t;\n"
                    "  function automatic logic [31:0] fm(input logic [31:0] s, input logic [2:0] k);\n"
                    "    ml_t r; r.a = s[31:16]; r.b = s[15:0]; return r << k;\n"
                    "  endfunction\n"
                    "  assign y = fm(s, k);\n"
                    "endmodule\n",
                ),
                (
                    "1g11_expl_then_wild",
                    5.1,
                    "package p; parameter int PW = 4; endpackage\n"
                    "package q; parameter int PW = 20; endpackage\n"
                    "parameter int PW = 16;\n"
                    "module top(input logic [7:0] s, input logic [2:0] k, output logic [7:0] y);\n"
                    "  import p::PW;\n"
                    "  import q::*;\n"
                    "  typedef struct packed { logic [PW-1:0] a; logic [PW-1:0] b; } ml_t;\n"
                    "  function automatic logic [7:0] fm(input logic [7:0] s, input logic [2:0] k);\n"
                    "    ml_t r; r.a = s[7:4]; r.b = s[3:0]; return r << k;\n"
                    "  endfunction\n"
                    "  assign y = fm(s, k);\n"
                    "endmodule\n",
                ),
                (
                    "two_pkgs_nocu_imp_p",
                    5.1,
                    "package p; parameter int PW = 4; endpackage\n"
                    "package q; parameter int PW = 20; endpackage\n"
                    "module top(input logic [7:0] s, input logic [2:0] k, output logic [7:0] y);\n"
                    "  import p::*;\n"
                    "  typedef struct packed { logic [PW-1:0] a; logic [PW-1:0] b; } ml_t;\n"
                    "  function automatic logic [7:0] fm(input logic [7:0] s, input logic [2:0] k);\n"
                    "    ml_t r; r.a = s[7:4]; r.b = s[3:0]; return r << k;\n"
                    "  endfunction\n"
                    "  assign y = fm(s, k);\n"
                    "endmodule\n",
                ),
            )
            for nm, exp_y, src in r3_cases:
                sv_r3 = _write_file(os.path.join(td, f"{nm}.sv"), src)
                pr3, dr3, _ = _run_lde_json([sv_r3], "top")
                self.assertEqual(pr3.returncode, 0, (nm, pr3.stdout, pr3.stderr))
                self.assertAlmostEqual(_paths_by_ep(dr3)["top.y"]["comb_fo4"], exp_y, places=1, msg=nm)

            r4_cases = (
                (
                    "cu_expl_p_lp_and_mod",
                    {"top.y_cu": 5.1, "top.y_mod": 5.1},
                    "package p; parameter int PW = 4; endpackage\n"
                    "package q; parameter int PW = 20; endpackage\n"
                    "import p::PW;\n"
                    "localparam int LPW = PW;\n"
                    "typedef struct packed { logic [LPW-1:0] a; logic [LPW-1:0] b; } cu_t;\n"
                    "module top(input logic [7:0] s, input logic [2:0] k,\n"
                    "           output logic [7:0] y_cu, output logic [7:0] y_mod);\n"
                    "  typedef struct packed { logic [LPW-1:0] a; logic [LPW-1:0] b; } mt_t;\n"
                    "  function automatic logic [7:0] fc(input logic [7:0] s, input logic [2:0] k);\n"
                    "    cu_t r; r.a = s[7:4]; r.b = s[3:0]; return r << k;\n"
                    "  endfunction\n"
                    "  function automatic logic [7:0] fm(input logic [7:0] s, input logic [2:0] k);\n"
                    "    mt_t r; r.a = s[7:4]; r.b = s[3:0]; return r << k;\n"
                    "  endfunction\n"
                    "  assign y_cu = fc(s, k);\n"
                    "  assign y_mod = fm(s, k);\n"
                    "endmodule\n",
                ),
                (
                    "cu_wild_p_unimp_q",
                    {"top.y_cu": 5.1, "top.y_mod": 5.1},
                    "package p; parameter int PW = 4; endpackage\n"
                    "package q; parameter int PW = 20; endpackage\n"
                    "import p::*;\n"
                    "typedef struct packed { logic [PW-1:0] a; logic [PW-1:0] b; } cu_t;\n"
                    "module top(input logic [7:0] s, input logic [2:0] k,\n"
                    "           output logic [7:0] y_cu, output logic [7:0] y_mod);\n"
                    "  typedef struct packed { logic [PW-1:0] a; logic [PW-1:0] b; } mt_t;\n"
                    "  function automatic logic [7:0] fc(input logic [7:0] s, input logic [2:0] k);\n"
                    "    cu_t r; r.a = s[7:4]; r.b = s[3:0]; return r << k;\n"
                    "  endfunction\n"
                    "  function automatic logic [7:0] fm(input logic [7:0] s, input logic [2:0] k);\n"
                    "    mt_t r; r.a = s[7:4]; r.b = s[3:0]; return r << k;\n"
                    "  endfunction\n"
                    "  assign y_cu = fc(s, k);\n"
                    "  assign y_mod = fm(s, k);\n"
                    "endmodule\n",
                ),
                (
                    "cu_expl_then_wild_two_pkgs",
                    {"top.y_cu": 5.1},
                    "package p; parameter int PW = 4; endpackage\n"
                    "package q; parameter int PW = 20; endpackage\n"
                    "import p::PW;\n"
                    "import q::*;\n"
                    "typedef struct packed { logic [PW-1:0] a; logic [PW-1:0] b; } cu_t;\n"
                    "module top(input logic [7:0] s, input logic [2:0] k, output logic [7:0] y_cu);\n"
                    "  function automatic logic [7:0] fc(input logic [7:0] s, input logic [2:0] k);\n"
                    "    cu_t r; r.a = s[7:4]; r.b = s[3:0]; return r << k;\n"
                    "  endfunction\n"
                    "  assign y_cu = fc(s, k);\n"
                    "endmodule\n",
                ),
                (
                    "cu_reexport_pkg",
                    {"top.y_cu": 5.1, "top.y_mod": 5.1},
                    "package base; parameter int PW = 4; endpackage\n"
                    "package mid; import base::PW; export base::*; endpackage\n"
                    "package q; parameter int PW = 20; endpackage\n"
                    "import mid::PW;\n"
                    "localparam int LPW = PW;\n"
                    "typedef struct packed { logic [LPW-1:0] a; logic [LPW-1:0] b; } cu_t;\n"
                    "module top(input logic [7:0] s, input logic [2:0] k,\n"
                    "           output logic [7:0] y_cu, output logic [7:0] y_mod);\n"
                    "  typedef struct packed { logic [LPW-1:0] a; logic [LPW-1:0] b; } mt_t;\n"
                    "  function automatic logic [7:0] fc(input logic [7:0] s, input logic [2:0] k);\n"
                    "    cu_t r; r.a = s[7:4]; r.b = s[3:0]; return r << k;\n"
                    "  endfunction\n"
                    "  function automatic logic [7:0] fm(input logic [7:0] s, input logic [2:0] k);\n"
                    "    mt_t r; r.a = s[7:4]; r.b = s[3:0]; return r << k;\n"
                    "  endfunction\n"
                    "  assign y_cu = fc(s, k);\n"
                    "  assign y_mod = fm(s, k);\n"
                    "endmodule\n",
                ),
                (
                    "cu_wild_shadowed_by_cu_clog2_lp",
                    {"top.y_cu": 6.8, "top.y_mod": 6.8},
                    "package p; parameter int A = 4; parameter int B = 20; endpackage\n"
                    "import p::*;\n"
                    "localparam int B = A + $clog2(A);\n"
                    "typedef struct packed { logic [B-1:0] a; logic [B-1:0] b; } cu_t;\n"
                    "module top(input logic [11:0] s, input logic [2:0] k,\n"
                    "           output logic [11:0] y_cu, output logic [11:0] y_mod);\n"
                    "  typedef struct packed { logic [B-1:0] a; logic [B-1:0] b; } mt_t;\n"
                    "  function automatic logic [11:0] fc(input logic [11:0] s, input logic [2:0] k);\n"
                    "    cu_t r; r.a = s[11:6]; r.b = s[5:0]; return r << k;\n"
                    "  endfunction\n"
                    "  function automatic logic [11:0] fm(input logic [11:0] s, input logic [2:0] k);\n"
                    "    mt_t r; r.a = s[11:6]; r.b = s[5:0]; return r << k;\n"
                    "  endfunction\n"
                    "  assign y_cu = fc(s, k);\n"
                    "  assign y_mod = fm(s, k);\n"
                    "endmodule\n",
                ),
            )
            for nm, exps, src in r4_cases:
                sv_r4 = _write_file(os.path.join(td, f"{nm}.sv"), src)
                pr4, dr4, _ = _run_lde_json([sv_r4], "top")
                self.assertEqual(pr4.returncode, 0, (nm, pr4.stdout, pr4.stderr))
                eps_r4 = _paths_by_ep(dr4)
                for ep_name, exp_v in exps.items():
                    self.assertAlmostEqual(eps_r4[ep_name]["comb_fo4"], exp_v, places=1, msg=(nm, ep_name))

            f_r4_pkgs = _write_file(
                os.path.join(td, "r4_pkgs.sv"),
                "package p; parameter int PW = 4; endpackage\n"
                "package q; parameter int PW = 20; endpackage\n",
            )
            f_r4_top = _write_file(
                os.path.join(td, "r4_top.sv"),
                "import p::PW;\n"
                "localparam int LPW = PW;\n"
                "typedef struct packed { logic [LPW-1:0] a; logic [LPW-1:0] b; } cu_t;\n"
                "module top(input logic [7:0] s, input logic [2:0] k,\n"
                "           output logic [7:0] y_cu, output logic [7:0] y_mod);\n"
                "  typedef struct packed { logic [LPW-1:0] a; logic [LPW-1:0] b; } mt_t;\n"
                "  function automatic logic [7:0] fc(input logic [7:0] s, input logic [2:0] k);\n"
                "    cu_t r; r.a = s[7:4]; r.b = s[3:0]; return r << k;\n"
                "  endfunction\n"
                "  function automatic logic [7:0] fm(input logic [7:0] s, input logic [2:0] k);\n"
                "    mt_t r; r.a = s[7:4]; r.b = s[3:0]; return r << k;\n"
                "  endfunction\n"
                "  assign y_cu = fc(s, k);\n"
                "  assign y_mod = fm(s, k);\n"
                "endmodule\n",
            )
            pr4s, dr4s, _ = _run_lde_json([f_r4_pkgs, f_r4_top], "top")
            self.assertEqual(pr4s.returncode, 0, ("cu_expl_p_lp_and_mod_2file", pr4s.stdout, pr4s.stderr))
            eps_r4s = _paths_by_ep(dr4s)
            self.assertAlmostEqual(eps_r4s["top.y_cu"]["comb_fo4"], 5.1, places=1)
            self.assertAlmostEqual(eps_r4s["top.y_mod"]["comb_fo4"], 5.1, places=1)

            r5_pkg_cases = (
                (
                    "adv1_n_gt_mid",
                    "package a; parameter int PW = 20; endpackage\n"
                    "package z; parameter int PW = 4; endpackage\n"
                    "package n; import z::PW; export z::*; endpackage\n"
                    "package mid; import a::*; import n::PW; export n::PW; export *::*; endpackage\n",
                ),
                (
                    "adv2c_n_gt_mid",
                    "package a; parameter int PW = 20; endpackage\n"
                    "package z; parameter int PW = 4; endpackage\n"
                    "package n; import z::PW; export *::*; endpackage\n"
                    "package mid; import a::*; import n::PW; export n::PW; export *::*; endpackage\n",
                ),
                (
                    "adv1_ctrl_b_lt_mid",
                    "package a; parameter int PW = 20; endpackage\n"
                    "package z; parameter int PW = 4; endpackage\n"
                    "package b; import z::PW; export z::*; endpackage\n"
                    "package mid; import a::*; import b::PW; export b::PW; export *::*; endpackage\n",
                ),
                (
                    "r6_exp_a_wild_then_z_expl",
                    "package a; parameter int PW = 20; endpackage\n"
                    "package z; parameter int PW = 4; endpackage\n"
                    "package mid; import a::*; import z::PW; export a::*; export z::*; endpackage\n",
                ),
                (
                    "r6_exp_z_wild_then_a_expl",
                    "package a; parameter int PW = 4; endpackage\n"
                    "package z; parameter int PW = 20; endpackage\n"
                    "package mid; import a::PW; import z::*; export z::*; export a::*; endpackage\n",
                ),
                (
                    "r6_exp_both_wild_and_expl_same_pkg",
                    "package a; parameter int PW = 20; endpackage\n"
                    "package z; parameter int PW = 4; endpackage\n"
                    "package mid; import a::*; import z::*; import z::PW; export a::*; export z::*; endpackage\n",
                ),
            )
            r5_top_tail = (
                "import mid::PW;\n"
                "localparam int LPW = PW;\n"
                "typedef struct packed { logic [LPW-1:0] a; logic [LPW-1:0] b; } cu_t;\n"
                "module top(input logic [7:0] s, input logic [2:0] k,\n"
                "           output logic [7:0] y_cu, output logic [7:0] y_mod);\n"
                "  typedef struct packed { logic [LPW-1:0] a; logic [LPW-1:0] b; } mt_t;\n"
                "  function automatic logic [7:0] fc(input logic [7:0] s, input logic [2:0] k);\n"
                "    cu_t r; r.a = s[7:4]; r.b = s[3:0]; return r << k;\n"
                "  endfunction\n"
                "  function automatic logic [7:0] fm(input logic [7:0] s, input logic [2:0] k);\n"
                "    mt_t r; r.a = s[7:4]; r.b = s[3:0]; return r << k;\n"
                "  endfunction\n"
                "  assign y_cu = fc(s, k);\n"
                "  assign y_mod = fm(s, k);\n"
                "endmodule\n"
            )
            for nm, p_src in r5_pkg_cases:
                sv_r5 = _write_file(os.path.join(td, f"{nm}.sv"), p_src + r5_top_tail)
                pr5, dr5, _ = _run_lde_json([sv_r5], "top")
                self.assertEqual(pr5.returncode, 0, (nm, pr5.stdout, pr5.stderr))
                eps_r5 = _paths_by_ep(dr5)
                self.assertAlmostEqual(eps_r5["top.y_cu"]["comb_fo4"], 5.1, places=1, msg=nm)
                self.assertAlmostEqual(eps_r5["top.y_mod"]["comb_fo4"], 5.1, places=1, msg=nm)

            r5_mod_tail = (
                "module top(input logic [7:0] s, input logic [2:0] k,\n"
                "           output logic [7:0] y_cu, output logic [7:0] y_mod);\n"
                "  typedef struct packed { logic [LPW-1:0] a; logic [LPW-1:0] b; } mt_t;\n"
                "  function automatic logic [7:0] fc(input logic [7:0] s, input logic [2:0] k);\n"
                "    cu_t r; r.a = s[7:4]; r.b = s[3:0]; return r << k;\n"
                "  endfunction\n"
                "  function automatic logic [7:0] fm(input logic [7:0] s, input logic [2:0] k);\n"
                "    mt_t r; r.a = s[7:4]; r.b = s[3:0]; return r << k;\n"
                "  endfunction\n"
                "  assign y_cu = fc(s, k);\n"
                "  assign y_mod = fm(s, k);\n"
                "endmodule\n"
            )
            r5_mf_cases = (
                (
                    "adv4_wild",
                    [
                        (
                            "adv4_f1_top.sv",
                            "package p; parameter int PW = 4; endpackage\n"
                            "package q; parameter int PW = 20; endpackage\n"
                            "import p::*;\n"
                            "localparam int LPW = PW;\n"
                            "typedef struct packed { logic [LPW-1:0] a; logic [LPW-1:0] b; } cu_t;\n"
                            + r5_mod_tail,
                        ),
                        ("adv4_f2_other.sv", "import q::*;\n"),
                    ],
                ),
                (
                    "adv4c_expl",
                    [
                        (
                            "adv4c_f1_top.sv",
                            "package p; parameter int PW = 4; endpackage\n"
                            "package q; parameter int PW = 20; endpackage\n"
                            "import p::PW;\n"
                            "localparam int LPW = PW;\n"
                            "typedef struct packed { logic [LPW-1:0] a; logic [LPW-1:0] b; } cu_t;\n"
                            + r5_mod_tail,
                        ),
                        ("adv4c_f2_other.sv", "import q::PW;\n"),
                    ],
                ),
                (
                    "adv4d_rev",
                    [
                        (
                            "adv4d_f2_top.sv",
                            "import p::PW;\n"
                            "localparam int LPW = PW;\n"
                            "typedef struct packed { logic [LPW-1:0] a; logic [LPW-1:0] b; } cu_t;\n"
                            + r5_mod_tail,
                        ),
                        (
                            "adv4d_f1_other.sv",
                            "package p; parameter int PW = 4; endpackage\n"
                            "parameter int PW = 20;\n",
                        ),
                    ],
                ),
            )
            for nm, file_specs in r5_mf_cases:
                paths = [_write_file(os.path.join(td, fn), txt) for fn, txt in file_specs]
                pm, dm, _ = _run_lde_json(paths, "top")
                self.assertEqual(pm.returncode, 0, (nm, pm.stdout, pm.stderr))
                eps_m = _paths_by_ep(dm)
                self.assertAlmostEqual(eps_m["top.y_cu"]["comb_fo4"], 5.1, places=1, msg=nm)
                self.assertAlmostEqual(eps_m["top.y_mod"]["comb_fo4"], 5.1, places=1, msg=nm)

            sv_post_imp = _write_file(
                os.path.join(td, "single_post_mod_imp.sv"),
                "package p; parameter int PW = 4; endpackage\n"
                "package q; parameter int PW = 20; endpackage\n"
                "import p::*;\n"
                "localparam int LPW = PW;\n"
                "typedef struct packed { logic [LPW-1:0] a; logic [LPW-1:0] b; } cu_t;\n"
                + r5_mod_tail
                + "import q::*;\n",
            )
            ppi, dpi, _ = _run_lde_json([sv_post_imp], "top")
            self.assertEqual(ppi.returncode, 0, (ppi.stdout, ppi.stderr))
            eps_pi = _paths_by_ep(dpi)
            self.assertAlmostEqual(eps_pi["top.y_cu"]["comb_fo4"], 5.1, places=1)
            self.assertAlmostEqual(eps_pi["top.y_mod"]["comb_fo4"], 5.1, places=1)

            sv_two_mod = _write_file(
                os.path.join(td, "two_mod_full_cu_scope.sv"),
                "package p; parameter int PW = 4; endpackage\n"
                "package q; parameter int PW = 20; endpackage\n"
                "import p::*;\n"
                "module sub_p(input logic [39:0] s, input logic [2:0] k, output logic [39:0] y);\n"
                "  typedef struct packed { logic [PW-1:0] a; logic [PW-1:0] b; } mp_t;\n"
                "  function automatic logic [39:0] fp(input logic [39:0] s, input logic [2:0] k);\n"
                "    mp_t r; r.a = s[39:20]; r.b = s[19:0]; return r << k;\n"
                "  endfunction\n"
                "  assign y = fp(s, k);\n"
                "endmodule\n"
                "import q::PW;\n"
                "module top(input logic [39:0] s, input logic [2:0] k,\n"
                "           output logic [39:0] y_p, output logic [39:0] y_q);\n"
                "  typedef struct packed { logic [PW-1:0] a; logic [PW-1:0] b; } mq_t;\n"
                "  function automatic logic [39:0] fq(input logic [39:0] s, input logic [2:0] k);\n"
                "    mq_t r; r.a = s[39:20]; r.b = s[19:0]; return r << k;\n"
                "  endfunction\n"
                "  sub_p u_p(.s(s), .k(k), .y(y_p));\n"
                "  assign y_q = fq(s, k);\n"
                "endmodule\n",
            )
            ptm, dtm, _ = _run_lde_json([sv_two_mod], "top")
            self.assertEqual(ptm.returncode, 0, (ptm.stdout, ptm.stderr))
            eps_tm = _paths_by_ep(dtm)
            self.assertAlmostEqual(eps_tm["top.y_p"]["comb_fo4"], 10.2, places=1)
            self.assertAlmostEqual(eps_tm["top.y_q"]["comb_fo4"], 10.2, places=1)

    def test_keep45_residual_union_array_cross_member_reads(self):
        with tempfile.TemporaryDirectory(prefix="lde_r15_k45_") as td:
            sv_pk = _write_file(
                os.path.join(td, "k45_packed.sv"),
                "module top(input logic [31:0] s, output logic y, output logic y_uninit);\n"
                "  function automatic logic f(input logic [31:0] s);\n"
                "    typedef union packed { logic [15:0] w; logic [1:0][7:0] b; } v_t;\n"
                "    typedef v_t [1:0] u_t;\n"
                "    u_t r;\n"
                "    r[0].w = s[15:0]; r[1].b[0] = s[23:16]; r[1].b[1] = s[31:24];\n"
                "    return ^({r[1].w, r[0].b[1], r[0].b[0]});\n"
                "  endfunction\n"
                "  function automatic logic g(input logic [31:0] s);\n"
                "    typedef union packed { logic [15:0] w; logic [1:0][7:0] b; } v_t;\n"
                "    typedef v_t [1:0] u_t;\n"
                "    u_t r;\n"
                "    r[0].w = s[15:0];\n"
                "    return ^r[1].w;\n"
                "  endfunction\n"
                "  assign y = f(s);\n"
                "  assign y_uninit = g(s);\n"
                "endmodule\n",
            )
            pp, dp, _ = _run_lde_json([sv_pk], "top")
            self.assertEqual(pp.returncode, 0, (pp.stdout, pp.stderr))
            eps_p = _paths_by_ep(dp)
            self.assertAlmostEqual(eps_p["top.y"]["comb_fo4"], 7.5, places=1)
            self.assertNotIn("top.y_uninit", eps_p)

            sv_up = _write_file(
                os.path.join(td, "k45_unpacked.sv"),
                "module top(input logic [31:0] s, output logic y);\n"
                "  function automatic logic f(input logic [31:0] s);\n"
                "    typedef union packed { logic [15:0] w; logic [1:0][7:0] b; } v_t;\n"
                "    v_t r [1:0];\n"
                "    r[0].w = s[15:0]; r[1].b[0] = s[23:16]; r[1].b[1] = s[31:24];\n"
                "    return ^({r[1].w, r[0].b[1], r[0].b[0]});\n"
                "  endfunction\n"
                "  assign y = f(s);\n"
                "endmodule\n",
            )
            pu, du, _ = _run_lde_json([sv_up], "top")
            self.assertEqual(pu.returncode, 0, (pu.stdout, pu.stderr))
            self.assertAlmostEqual(_paths_by_ep(du)["top.y"]["comb_fo4"], 7.5, places=1)

            sv_su = _write_file(
                os.path.join(td, "k45_struct_union.sv"),
                "module top(input logic [31:0] s, output logic y);\n"
                "  function automatic logic f(input logic [31:0] s);\n"
                "    typedef union packed { logic [15:0] w; logic [1:0][7:0] b; } v_t;\n"
                "    typedef struct packed { v_t [1:0] u; } st_t;\n"
                "    st_t r;\n"
                "    r.u[0].w = s[15:0]; r.u[1].b[0] = s[23:16]; r.u[1].b[1] = s[31:24];\n"
                "    return ^({r.u[1].w, r.u[0].b[1], r.u[0].b[0]});\n"
                "  endfunction\n"
                "  assign y = f(s);\n"
                "endmodule\n",
            )
            psu, dsu, _ = _run_lde_json([sv_su], "top")
            self.assertEqual(psu.returncode, 0, (psu.stdout, psu.stderr))
            self.assertAlmostEqual(_paths_by_ep(dsu)["top.y"]["comb_fo4"], 7.5, places=1)

            sv_dyn = _write_file(
                os.path.join(td, "k45_dyn.sv"),
                "module top(input logic [31:0] s, input logic idx, output logic y, output logic y_w);\n"
                "  function automatic logic f(input logic [31:0] s, input logic idx);\n"
                "    typedef union packed { logic [15:0] w; logic [1:0][7:0] b; } v_t;\n"
                "    typedef v_t [1:0] u_t;\n"
                "    u_t r;\n"
                "    r[0].w = s[15:0]; r[1].b[0] = s[23:16]; r[1].b[1] = s[31:24];\n"
                "    return ^r[idx].b[0];\n"
                "  endfunction\n"
                "  function automatic logic fw(input logic [31:0] s, input logic idx);\n"
                "    typedef union packed { logic [15:0] w; logic [1:0][7:0] b; } v_t;\n"
                "    typedef v_t [1:0] u_t;\n"
                "    u_t r;\n"
                "    r[0].w = s[15:0]; r[1].b[0] = s[23:16]; r[1].b[1] = s[31:24];\n"
                "    return ^r[idx].w;\n"
                "  endfunction\n"
                "  assign y = f(s, idx);\n"
                "  assign y_w = fw(s, idx);\n"
                "endmodule\n",
            )
            pd, dd, _ = _run_lde_json([sv_dyn], "top")
            self.assertEqual(pd.returncode, 0, (pd.stdout, pd.stderr))
            eps_d = _paths_by_ep(dd)
            self.assertAlmostEqual(eps_d["top.y"]["comb_fo4"], 6.2, places=1)
            self.assertAlmostEqual(eps_d["top.y_w"]["comb_fo4"], 7.7, places=1)

    def test_determinism_cache_and_workers_parity(self):
        with tempfile.TemporaryDirectory(prefix="lde_r15_det_") as td:
            sv = _write_file(
                os.path.join(td, "det15.sv"),
                "parameter int PW = 20;\n"
                "typedef struct packed { logic [PW-1:0] a; logic [PW-1:0] b; } p_t;\n"
                "module top(input logic [39:0] s, input logic [15:0] a, b, input logic [63:0] m_in,\n"
                "           input logic [7:0] d, input logic [2:0] k,\n"
                "           output logic [39:0] y_s, output logic [7:0] y_w, output logic [7:0] y_p);\n"
                "  function automatic logic [39:0] fs(input logic [39:0] s, input logic [2:0] k);\n"
                "    p_t r; r.a = s[39:20]; r.b = s[19:0]; return r << k;\n"
                "  endfunction\n"
                "  logic [63:0] m; assign m = a * b;\n"
                "  logic [15:0] c; assign c = {d, d[7:1], m[17]};\n"
                "  function automatic logic [7:0] fp(input logic [15:0] x);\n"
                "    logic [7:0] r; r = 0;\n"
                "    for (int i = 0; i < 16; i++) if (x[i]) r = i;\n"
                "    return r;\n"
                "  endfunction\n"
                "  logic [7:0] cw, vw; int iw;\n"
                "  always_comb begin\n"
                "    cw = d; iw = 0;\n"
                "    while (iw < 8) begin\n"
                "      vw = cw ^ m_in[iw*8+:8];\n"
                "      cw = vw[7] ? ({vw[6:0], 1'b0} ^ 8'h1d) : {vw[6:0], 1'b0};\n"
                "      iw = iw + 1;\n"
                "    end\n"
                "  end\n"
                "  assign y_s = fs(s, k);\n"
                "  assign y_w = cw;\n"
                "  assign y_p = fp(c);\n"
                "endmodule\n",
            )
            p1, d1, _ = _run_lde_json([sv], "top")
            p2, d2, _ = _run_lde_json([sv], "top")
            self.assertEqual(p1.returncode, 0, (p1.stdout, p1.stderr))
            self.assertEqual(p2.returncode, 0, (p2.stdout, p2.stderr))
            self.assertEqual(d1, d2)

            cache_dir = os.path.join(td, "cache")
            pc, dc, _ = _run_lde_json([sv], "top", extra_args=("--cache", cache_dir))
            pw, dw, _ = _run_lde_json([sv], "top", extra_args=("--cache", cache_dir))
            self.assertEqual(pc.returncode, 0, (pc.stdout, pc.stderr))
            self.assertEqual(pw.returncode, 0, (pw.stdout, pw.stderr))
            self.assertEqual(dc, dw)
            self.assertEqual(dc, d1)

            pwk, dwk, _ = _run_lde_json([sv], "top", extra_args=("--workers", "2"))
            self.assertEqual(pwk.returncode, 0, (pwk.stdout, pwk.stderr))
            self.assertEqual(_paths_by_ep(dwk)["top.y_s"]["comb_fo4"], _paths_by_ep(d1)["top.y_s"]["comb_fo4"])
            self.assertEqual(_paths_by_ep(dwk)["top.y_w"]["comb_fo4"], _paths_by_ep(d1)["top.y_w"]["comb_fo4"])
            self.assertEqual(_paths_by_ep(dwk)["top.y_p"]["comb_fo4"], _paths_by_ep(d1)["top.y_p"]["comb_fo4"])


if __name__ == "__main__":
    unittest.main()
