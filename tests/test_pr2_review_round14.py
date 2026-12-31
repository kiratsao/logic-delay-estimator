#!/usr/bin/env python3
"""PR #2 Round 14 review regression suite (KEEP-42, KEEP-43, KEEP-32(c), KEEP-44, KEEP-45)."""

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
    with tempfile.TemporaryDirectory(prefix="lde_pr2r14_") as td:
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


class TestPr2ReviewRound14(unittest.TestCase):
    def test_keep42_priority_mux_chain_and_shift_non_regression(self):
        with tempfile.TemporaryDirectory(prefix="lde_r14_k42_") as td:
            for n in (40, 48, 64, 96, 128):
                sv = _write_file(
                    os.path.join(td, f"prio_{n}.sv"),
                    f"module top(input logic [{n - 1}:0] e, output logic [7:0] y);\n"
                    f"  function automatic logic [7:0] f(input logic [{n - 1}:0] x);\n"
                    "    logic [7:0] r;\n"
                    "    r = 0;\n"
                    f"    for (int i = 0; i < {n}; i++) if (x[i]) r = i;\n"
                    "    return r;\n"
                    "  endfunction\n"
                    "  assign y = f(e);\n"
                    "endmodule\n",
                )
                proc, data, _ = _run_lde_json([sv], "top")
                self.assertEqual(proc.returncode, 0, (proc.stdout, proc.stderr))
                eps = _paths_by_ep(data)
                self.assertAlmostEqual(eps["top.y"]["comb_fo4"], round(1.7 * n, 2), places=1)

            # Explicit wire control at N=64 matches loop output.
            wire_lines = ["  logic [7:0] r_0; assign r_0 = e[0] ? 8'd0 : 8'd0;\n"]
            for k in range(1, 64):
                wire_lines.append(
                    f"  logic [7:0] r_{k}; assign r_{k} = e[{k}] ? 8'd{k} : r_{k - 1};\n"
                )
            sv_ctrl = _write_file(
                os.path.join(td, "prio_64_ctrl.sv"),
                "module top(input logic [63:0] e, output logic [7:0] y);\n"
                + "".join(wire_lines)
                + "  assign y = r_63;\n"
                "endmodule\n",
            )
            p_c, d_c, _ = _run_lde_json([sv_ctrl], "top")
            self.assertEqual(p_c.returncode, 0, (p_c.stdout, p_c.stderr))
            self.assertAlmostEqual(_paths_by_ep(d_c)["top.y"]["comb_fo4"], 108.8, places=1)

            # Late init arm must dominate over earlier mux stages if deeper than the chain.
            sv_late = _write_file(
                os.path.join(td, "prio_late_init.sv"),
                "module top(input logic [63:0] e, input logic [31:0] a, b, output logic [7:0] y);\n"
                "  logic [31:0] m; assign m = a * b;\n"
                "  function automatic logic [7:0] f(input logic [63:0] x, input logic [7:0] init_v);\n"
                "    logic [7:0] r;\n"
                "    r = init_v;\n"
                "    for (int i = 0; i < 64; i++) if (x[i]) r = i;\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(e, m[7:0]);\n"
                "endmodule\n",
            )
            p_l, d_l, _ = _run_lde_json([sv_late], "top")
            self.assertEqual(p_l.returncode, 0, (p_l.stdout, p_l.stderr))
            self.assertGreaterEqual(_paths_by_ep(d_l)["top.y"]["comb_fo4"], 108.8)

            # KEEP-32(b) 256-step conditional shift stays at 844.8.
            sv_sh = _write_file(
                os.path.join(td, "shift256.sv"),
                "module top(input logic [31:0] a, input logic [255:0] x, output logic [31:0] y);\n"
                "  function automatic logic [31:0] f(input logic [31:0] c, input logic [255:0] s);\n"
                "    logic [31:0] r; r = c;\n"
                "    for (int i = 0; i < 256; i++) if (s[i]) r = {r[30:0], r[31] ^ r[21]};\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(a, x);\n"
                "endmodule\n",
            )
            p_s, d_s, _ = _run_lde_json([sv_sh], "top")
            self.assertEqual(p_s.returncode, 0, (p_s.stdout, p_s.stderr))
            self.assertAlmostEqual(_paths_by_ep(d_s)["top.y"]["comb_fo4"], 844.8, places=1)

    def test_keep43_loop_temp_feedback_and_keep36(self):
        with tempfile.TemporaryDirectory(prefix="lde_r14_k43_") as td:
            cases = [
                (
                    "repro_a",
                    "module top(input logic clk, input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                    "  logic [63:0] m; assign m = a * b;\n"
                    "  logic [7:0] c; logic fb;\n"
                    "  always_comb begin\n"
                    "    c = d;\n"
                    "    for (int i = 0; i < 8; i++) begin\n"
                    "      fb = c[7] ^ m[i];\n"
                    "      c = fb ? ({c[6:0], 1'b0} ^ 8'h7) : {c[6:0], 1'b0};\n"
                    "    end\n"
                    "  end\n"
                    "  assign y = c;\n"
                    "endmodule\n",
                    50.4,
                ),
                (
                    "repro_a_rev",
                    "module top(input logic clk, input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                    "  logic [63:0] m; assign m = a * b;\n"
                    "  logic [7:0] c; logic fb;\n"
                    "  always_comb begin\n"
                    "    c = d;\n"
                    "    for (int i = 0; i < 8; i++) begin\n"
                    "      fb = m[i] ^ c[7];\n"
                    "      c = fb ? ({c[6:0], 1'b0} ^ 8'h7) : {c[6:0], 1'b0};\n"
                    "    end\n"
                    "  end\n"
                    "  assign y = c;\n"
                    "endmodule\n",
                    50.4,
                ),
                (
                    "repro_b",
                    "module top(input logic clk, input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                    "  logic [63:0] m; assign m = a * b;\n"
                    "  logic [7:0] c; logic t;\n"
                    "  always_comb begin\n"
                    "    c = d;\n"
                    "    for (int i = 0; i < 8; i++) begin\n"
                    "      t = c[7] ^ m[i];\n"
                    "      if (t) c = c + 8'h7;\n"
                    "    end\n"
                    "  end\n"
                    "  assign y = c;\n"
                    "endmodule\n",
                    44.0,
                ),
                (
                    "repro_or",
                    "module top(input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                    "  logic [63:0] m; assign m = a * b;\n"
                    "  logic [7:0] c; logic fb;\n"
                    "  always_comb begin\n"
                    "    c = d;\n"
                    "    for (int i = 0; i < 8; i++) begin\n"
                    "      fb = c[7] | m[i];\n"
                    "      c = fb ? ({c[6:0], 1'b0} ^ 8'h7) : {c[6:0], 1'b0};\n"
                    "    end\n"
                    "  end\n"
                    "  assign y = c;\n"
                    "endmodule\n",
                    43.3,
                ),
                (
                    "repro_and",
                    "module top(input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                    "  logic [63:0] m; assign m = a * b;\n"
                    "  logic [7:0] c; logic fb;\n"
                    "  always_comb begin\n"
                    "    c = d;\n"
                    "    for (int i = 0; i < 8; i++) begin\n"
                    "      fb = c[7] & m[i];\n"
                    "      c = fb ? ({c[6:0], 1'b0} ^ 8'h7) : {c[6:0], 1'b0};\n"
                    "    end\n"
                    "  end\n"
                    "  assign y = c;\n"
                    "endmodule\n",
                    43.3,
                ),
                (
                    "repro_case",
                    "module top(input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                    "  logic [63:0] m; assign m = a * b;\n"
                    "  logic [7:0] c; logic fb;\n"
                    "  always_comb begin\n"
                    "    c = d;\n"
                    "    for (int i = 0; i < 8; i++) begin\n"
                    "      fb = c[7] ^ m[i];\n"
                    "      case (fb)\n"
                    "        1'b1: c = {c[6:0], 1'b0} ^ 8'h7;\n"
                    "        default: c = {c[6:0], 1'b0};\n"
                    "      endcase\n"
                    "    end\n"
                    "  end\n"
                    "  assign y = c;\n"
                    "endmodule\n",
                    50.4,
                ),
                (
                    "repro_2temps",
                    "module top(input logic [63:0] a, b, input logic [7:0] d, output logic [7:0] y);\n"
                    "  logic [63:0] m; assign m = a * b;\n"
                    "  logic [7:0] c; logic t1, t2;\n"
                    "  always_comb begin\n"
                    "    c = d;\n"
                    "    for (int i = 0; i < 8; i++) begin\n"
                    "      t1 = c[7] ^ m[i];\n"
                    "      t2 = t1 ^ c[0];\n"
                    "      c = t2 ? ({c[6:0], 1'b0} ^ 8'h7) : {c[6:0], 1'b0};\n"
                    "    end\n"
                    "  end\n"
                    "  assign y = c;\n"
                    "endmodule\n",
                    46.7,
                ),
                (
                    "keep36_nonreg",
                    "module top(input logic [7:0] d, k, output logic [7:0] y);\n"
                    "  function automatic logic [7:0] g(input logic [7:0] v);\n"
                    "    return {v[6:0], v[7]};\n"
                    "  endfunction\n"
                    "  logic [7:0] c;\n"
                    "  always_comb begin\n"
                    "    c = d;\n"
                    "    for (int i = 0; i < 4; i++) c = g(c) ^ k;\n"
                    "  end\n"
                    "  assign y = c;\n"
                    "endmodule\n",
                    3.2,
                ),
            ]
            for name, code, min_fo4 in cases:
                sv = _write_file(os.path.join(td, f"{name}.sv"), code)
                proc, data, _ = _run_lde_json([sv], "top")
                self.assertEqual(proc.returncode, 0, (name, proc.stdout, proc.stderr))
                eps = _paths_by_ep(data)
                self.assertIn("top.y", eps, name)
                self.assertGreaterEqual(eps["top.y"]["comb_fo4"], min_fo4, name)

    def test_keep32c_scrambler_cpu_and_delay(self):
        tpl = (
            "module top(input logic [{w}:0] a, b, input logic [{w}:0] e, output logic [{w}:0] y);\n"
            "  function automatic logic [{w}:0] f(input logic [{w}:0] x, z, input logic [{w}:0] e);\n"
            "    logic [{w}:0] r, t, n; logic fb; r = x; t = z;\n"
            "    for (int i = 0; i < {n}; i++) begin r[i] = e[i] ^ t[57] ^ t[38]; t = {{t[{w2}:0], r[i]}}; end\n"
            "    return r;\n"
            "  endfunction\n"
            "  assign y = f(a, b, e);\n"
            "endmodule\n"
        )
        with tempfile.TemporaryDirectory(prefix="lde_r14_scr_") as td:
            for n, exp_fo4 in ((128, 409.6), (256, 819.2)):
                sv = _write_file(
                    os.path.join(td, f"scr{n}.sv"),
                    tpl.format(w=n - 1, w2=n - 2, n=n),
                )
                proc, data, cpu_s = _run_lde_json([sv], "top", max_paths="20")
                self.assertEqual(proc.returncode, 0, (proc.stdout, proc.stderr))
                self.assertNotIn("[DEPTH-LIMIT]", proc.stdout + proc.stderr)
                self.assertLess(cpu_s, 5.0, f"scr{n} cpu_s={cpu_s:.2f}")
                self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], exp_fo4, places=1)

    def test_keep32c_g2b_cpu_and_delay(self):
        tpl = (
            "module top(input logic [{w}:0] a, output logic [{w}:0] y);\n"
            "  function automatic logic [{w}:0] g2b(input logic [{w}:0] g);\n"
            "    logic [{w}:0] r;\n"
            "    r[{w}] = g[{w}];\n"
            "    for (int i = {w2}; i >= 0; i--) r[i] = r[i + 1] ^ g[i];\n"
            "    return r;\n"
            "  endfunction\n"
            "  assign y = g2b(a);\n"
            "endmodule\n"
        )
        with tempfile.TemporaryDirectory(prefix="lde_r14_g2b_") as td:
            for n, exp_fo4 in ((128, 11.2), (256, 216.0)):
                sv = _write_file(
                    os.path.join(td, f"g2b{n}.sv"),
                    tpl.format(w=n - 1, w2=n - 2),
                )
                proc, data, cpu_s = _run_lde_json([sv], "top", max_paths="1000")
                self.assertEqual(proc.returncode, 0, (proc.stdout, proc.stderr))
                self.assertNotIn("[DEPTH-LIMIT]", proc.stdout + proc.stderr)
                self.assertLess(cpu_s, 5.0, f"g2b{n} cpu_s={cpu_s:.2f}")
                self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], exp_fo4, places=1)

    def test_keep32c_calls64_96_alias_and_unused(self):
        with tempfile.TemporaryDirectory(prefix="lde_r14_calls_") as td:
            sv = _write_file(
                os.path.join(td, "calls64_96.sv"),
                "module top(input logic [31:0] a, b, e, output logic [31:0] y);\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, z, input logic [31:0] m);\n"
                "    logic [31:0] r; r = x;\n"
                "    for (int i = 0; i < 96; i++) r = r ^ (z + m[i % 32]);\n"
                "    return r;\n"
                "  endfunction\n"
                "  always_comb begin\n"
                "    y = '0;\n"
                "    for (int i = 0; i < 64; i++) y = y ^ f(a, b + i, e);\n"
                "  end\n"
                "endmodule\n",
            )
            proc, data, cpu_s = _run_lde_json([sv], "top", max_paths="20")
            self.assertEqual(proc.returncode, 0, (proc.stdout, proc.stderr))
            self.assertLess(cpu_s, 5.0, f"calls64_96 cpu_s={cpu_s:.2f}")
            self.assertAlmostEqual(_paths_by_ep(data)["top.y"]["comb_fo4"], 39.2, places=1)

            sv_alias = _write_file(
                os.path.join(td, "calls_alias.sv"),
                "module top(input logic [31:0] a, b, e, output logic [31:0] y_alias, y_ctrl);\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, z, input logic [31:0] m);\n"
                "    logic [31:0] r; r = x ^ z;\n"
                "    for (int i = 0; i < 4; i++) r = r ^ (m >> i);\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y_alias = f(a, a, e);\n"
                "  assign y_ctrl = f(a, b, e);\n"
                "endmodule\n",
            )
            p_a, d_a, _ = _run_lde_json([sv_alias], "top")
            self.assertEqual(p_a.returncode, 0, (p_a.stdout, p_a.stderr))
            eps_a = _paths_by_ep(d_a)
            self.assertAlmostEqual(eps_a["top.y_alias"]["comb_fo4"], 3.2, places=1)
            self.assertAlmostEqual(eps_a["top.y_ctrl"]["comb_fo4"], 4.8, places=1)

            sv_unused = _write_file(
                os.path.join(td, "calls_unused.sv"),
                "module top(input logic [31:0] a, b, input logic [63:0] m1, m2, output logic [31:0] y1, y2);\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, input logic [31:0] unused_arg);\n"
                "    logic [31:0] r; r = x;\n"
                "    for (int i = 0; i < 8; i++) r = r ^ (x >> i);\n"
                "    return r;\n"
                "  endfunction\n"
                "  wire [31:0] slow = m1[31:0] * m2[31:0];\n"
                "  assign y1 = f(a, b);\n"
                "  assign y2 = f(b, slow);\n"
                "endmodule\n",
            )
            p_u, d_u, _ = _run_lde_json([sv_unused], "top")
            self.assertEqual(p_u.returncode, 0, (p_u.stdout, p_u.stderr))
            eps_u = _paths_by_ep(d_u)
            self.assertAlmostEqual(eps_u["top.y1"]["comb_fo4"], 6.4, places=1)
            self.assertAlmostEqual(eps_u["top.y2"]["comb_fo4"], 6.4, places=1)

    def test_keep32c_gen_chain12_no_depth_limit(self):
        with tempfile.TemporaryDirectory(prefix="lde_r14_gen12_") as td:
            sv_arr = _write_file(
                os.path.join(td, "gen_arr.sv"),
                "module top(input logic [31:0] a, e, output logic [31:0] y);\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, input logic [31:0] m);\n"
                "    logic [31:0] r; r = x;\n"
                "    for (int i = 0; i < 96; i++) r = r ^ (m + i);\n"
                "    return r;\n"
                "  endfunction\n"
                "  logic [31:0] q [0:12]; assign q[0] = a;\n"
                "  genvar g;\n"
                "  generate for (g = 0; g < 12; g++) begin : gen_s assign q[g + 1] = f(q[g], e); end endgenerate\n"
                "  assign y = q[12];\n"
                "endmodule\n",
            )
            sv_wires = _write_file(
                os.path.join(td, "gen_wires.sv"),
                "module top(input logic [31:0] a, e, output logic [31:0] y);\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, input logic [31:0] m);\n"
                "    logic [31:0] r; r = x;\n"
                "    for (int i = 0; i < 96; i++) r = r ^ (m + i);\n"
                "    return r;\n"
                "  endfunction\n"
                "  logic [31:0] w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12;\n"
                "  assign w0=a; assign w1=f(w0,e); assign w2=f(w1,e); assign w3=f(w2,e); assign w4=f(w3,e);\n"
                "  assign w5=f(w4,e); assign w6=f(w5,e); assign w7=f(w6,e); assign w8=f(w7,e);\n"
                "  assign w9=f(w8,e); assign w10=f(w9,e); assign w11=f(w10,e); assign w12=f(w11,e);\n"
                "  assign y = w12;\n"
                "endmodule\n",
            )
            p_a, d_a, cpu_a = _run_lde_json([sv_arr], "top", max_paths="20")
            p_w, d_w, _ = _run_lde_json([sv_wires], "top", max_paths="20")
            self.assertEqual(p_a.returncode, 0, (p_a.stdout, p_a.stderr))
            self.assertEqual(p_w.returncode, 0, (p_w.stdout, p_w.stderr))
            self.assertNotIn("[DEPTH-LIMIT]", p_a.stdout + p_a.stderr)
            self.assertLess(cpu_a, 5.0, f"gen_chain12 cpu_s={cpu_a:.2f}")
            self.assertAlmostEqual(
                _paths_by_ep(d_a)["top.y"]["comb_fo4"],
                _paths_by_ep(d_w)["top.y"]["comb_fo4"],
                places=2,
            )

            sv_idx = _write_file(
                os.path.join(td, "gen_idx.sv"),
                "module top(input logic [31:0] a, e, output logic [31:0] y);\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, input logic [31:0] m, input int k);\n"
                "    logic [31:0] r; r = x;\n"
                "    for (int i = 0; i < 96; i++) r = r ^ (m + i + k);\n"
                "    return r;\n"
                "  endfunction\n"
                "  logic [31:0] q [0:12]; assign q[0] = a;\n"
                "  genvar g;\n"
                "  generate for (g = 0; g < 12; g++) begin : gen_s assign q[g + 1] = f(q[g], e, g); end endgenerate\n"
                "  assign y = q[12];\n"
                "endmodule\n",
            )
            sv_idx_w = _write_file(
                os.path.join(td, "gen_idx_w.sv"),
                "module top(input logic [31:0] a, e, output logic [31:0] y);\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, input logic [31:0] m, input int k);\n"
                "    logic [31:0] r; r = x;\n"
                "    for (int i = 0; i < 96; i++) r = r ^ (m + i + k);\n"
                "    return r;\n"
                "  endfunction\n"
                "  logic [31:0] w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12;\n"
                "  assign w0=a; assign w1=f(w0,e,0); assign w2=f(w1,e,1); assign w3=f(w2,e,2); assign w4=f(w3,e,3);\n"
                "  assign w5=f(w4,e,4); assign w6=f(w5,e,5); assign w7=f(w6,e,6); assign w8=f(w7,e,7);\n"
                "  assign w9=f(w8,e,8); assign w10=f(w9,e,9); assign w11=f(w10,e,10); assign w12=f(w11,e,11);\n"
                "  assign y = w12;\n"
                "endmodule\n",
            )
            p_i, d_i, cpu_i = _run_lde_json([sv_idx], "top", max_paths="20")
            p_iw, d_iw, _ = _run_lde_json([sv_idx_w], "top", max_paths="20")
            self.assertEqual(p_i.returncode, 0, (p_i.stdout, p_i.stderr))
            self.assertEqual(p_iw.returncode, 0, (p_iw.stdout, p_iw.stderr))
            self.assertNotIn("[DEPTH-LIMIT]", p_i.stdout + p_i.stderr)
            self.assertLess(cpu_i, 5.0, f"gen_chain12_idx cpu_s={cpu_i:.2f}")
            self.assertAlmostEqual(
                _paths_by_ep(d_i)["top.y"]["comb_fo4"],
                _paths_by_ep(d_iw)["top.y"]["comb_fo4"],
                places=2,
            )

    def test_keep44_struct_reduction_width(self):
        with tempfile.TemporaryDirectory(prefix="lde_r14_k44_") as td:
            sv = _write_file(
                os.path.join(td, "k44.sv"),
                "typedef struct packed {logic [15:0] p; logic [15:0] q;} st;\n"
                "typedef struct packed {st hi; st lo;} st2;\n"
                "module top(input logic [63:0] d64, input logic [31:0] d, input logic [15:0] a,\n"
                "           output logic y1, y1c, y2, y2c, y3, y4, y5, y6, y7);\n"
                "  function automatic logic f1(input logic [31:0] z, input logic [15:0] x);\n"
                "    st r; r = st'(z); r.p = x; return ^r;\n"
                "  endfunction\n"
                "  function automatic logic f2(input logic [63:0] z, input logic [15:0] x);\n"
                "    st2 r; r = st2'(z); r.hi.p = x; return ^r;\n"
                "  endfunction\n"
                "  function automatic logic f3(input logic [31:0] z, input logic [15:0] x);\n"
                "    st r; r = z; r.p = x; return ^r;\n"
                "  endfunction\n"
                "  function automatic logic f4(input logic [63:0] z, input logic [15:0] x);\n"
                "    st2 r; r = st2'(z); r.hi.p = x; return ^r.hi;\n"
                "  endfunction\n"
                "  function automatic logic f5(input logic [31:0] z, input logic [15:0] x);\n"
                "    st r; r = st'(z); r.p = x; return &r;\n"
                "  endfunction\n"
                "  function automatic logic f6(input logic [31:0] z, input logic [15:0] x);\n"
                "    st r; r = st'(z); r.p = x; return |r;\n"
                "  endfunction\n"
                "  function automatic logic f7(input logic [31:0] z, input logic [15:0] x);\n"
                "    st r; r = st'(z); r.p = x; return ~^r;\n"
                "  endfunction\n"
                "  assign y1 = f1(d, a);\n"
                "  logic [31:0] v1; assign v1 = {a, d[15:0]}; assign y1c = ^v1;\n"
                "  assign y2 = f2(d64, a);\n"
                "  logic [63:0] v2; assign v2 = {a, d64[47:0]}; assign y2c = ^v2;\n"
                "  assign y3 = f3(d, a);\n"
                "  assign y4 = f4(d64, a);\n"
                "  assign y5 = f5(d, a);\n"
                "  assign y6 = f6(d, a);\n"
                "  assign y7 = f7(d, a);\n"
                "endmodule\n",
            )
            proc, data, _ = _run_lde_json([sv], "top")
            self.assertEqual(proc.returncode, 0, (proc.stdout, proc.stderr))
            eps = _paths_by_ep(data)
            for ep, exp in (
                ("top.y1", 7.5), ("top.y1c", 7.5),
                ("top.y2", 9.0), ("top.y2c", 9.0),
                ("top.y3", 7.5), ("top.y4", 7.5),
                ("top.y5", 7.5), ("top.y6", 7.5), ("top.y7", 7.5),
            ):
                self.assertAlmostEqual(eps[ep]["comb_fo4"], exp, places=2, msg=ep)

    def test_keep45_union_cross_member_reads(self):
        with tempfile.TemporaryDirectory(prefix="lde_r14_k45_") as td:
            sv = _write_file(
                os.path.join(td, "k45.sv"),
                "typedef struct packed {logic [15:0] p; logic [15:0] q;} st;\n"
                "typedef union packed {logic [31:0] w; st s;} un;\n"
                "typedef struct packed {un u; logic [7:0] tag;} su_t;\n"
                "module top(input logic [31:0] b, d, input logic [15:0] a,\n"
                "           output logic [31:0] y1, y2, y3, y4, y5, y6, y7);\n"
                "  function automatic logic [31:0] f1(input logic [31:0] z, w, input logic [15:0] x);\n"
                "    un r; r.s.p = x; r.s.q = z[15:0]; return r.w * w;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f2(input logic [31:0] z, w, input logic [15:0] x);\n"
                "    un r; r.w = {x, z[15:0]}; return {r.s.p, r.s.q} * w;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f3(input logic [31:0] z, w, input logic [15:0] x);\n"
                "    union packed {logic [31:0] w; st s;} r;\n"
                "    r.s.p = x; r.s.q = z[15:0]; return r.w * w;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f4(input logic [31:0] z, w, input logic [15:0] x);\n"
                "    su_t su; su.u.s.p = x; su.u.s.q = z[15:0]; return su.u.w * w;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f5(input logic [31:0] z, w, input logic [15:0] x);\n"
                "    un r; r = '0; r.s.p = x; return r.w * w;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f6(input logic [31:0] w);\n"
                "    st r; return r.p * w;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f7(input logic [31:0] w, input logic [15:0] x);\n"
                "    un r; r.w = 0; r.s.p = x; return r.w * w;\n"
                "  endfunction\n"
                "  assign y1 = f1(d, b, a);\n"
                "  assign y2 = f2(d, b, a);\n"
                "  assign y3 = f3(d, b, a);\n"
                "  assign y4 = f4(d, b, a);\n"
                "  assign y5 = f5(d, b, a);\n"
                "  assign y6 = f6(b);\n"
                "  assign y7 = f7(b, a);\n"
                "endmodule\n",
            )
            proc, data, _ = _run_lde_json([sv], "top")
            self.assertEqual(proc.returncode, 0, (proc.stdout, proc.stderr))
            eps = _paths_by_ep(data)
            for ep in ("top.y1", "top.y2", "top.y3", "top.y4", "top.y5", "top.y7"):
                self.assertIn(ep, eps, ep)
                self.assertAlmostEqual(eps[ep]["comb_fo4"], 20.0, places=2, msg=ep)
            # Uninitialized st r; return r.p * w; carries __uninit_decl (not proven zero), so Mul bills 20.0.
            self.assertIn("top.y6", eps)
            self.assertAlmostEqual(eps["top.y6"]["comb_fo4"], 20.0, places=2)

    def test_determinism_and_cache_parity(self):
        with tempfile.TemporaryDirectory(prefix="lde_r14_det_") as td:
            sv = _write_file(
                os.path.join(td, "det.sv"),
                "typedef struct packed {logic [15:0] p; logic [15:0] q;} st;\n"
                "typedef union packed {logic [31:0] w; st s;} un;\n"
                "module top(input logic [63:0] e, input logic [31:0] a, b, output logic [31:0] y1, y2, output logic y3);\n"
                "  function automatic logic [7:0] prio(input logic [63:0] x);\n"
                "    logic [7:0] r; r = 0;\n"
                "    for (int i = 0; i < 64; i++) if (x[i]) r = i;\n"
                "    return r;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] uf(input logic [31:0] z, w);\n"
                "    un u; u.s.p = z[15:0]; u.s.q = w[15:0]; return u.w * w;\n"
                "  endfunction\n"
                "  function automatic logic rf(input logic [31:0] z);\n"
                "    st r; r = st'(z); r.p = a[15:0]; return ^r;\n"
                "  endfunction\n"
                "  assign y1 = {24'd0, prio(e)};\n"
                "  assign y2 = uf(a, b);\n"
                "  assign y3 = rf(b);\n"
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


if __name__ == "__main__":
    unittest.main()
