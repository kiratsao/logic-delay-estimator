#!/usr/bin/env python3
"""PR #2 Round 12 review regression suite (KEEP-32..36, KEEP-38..40, NOTE-83, NOTE-88)."""

import json
import os
import re
import resource
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")


def _run_lde_json(sv_files, top, extra_args=(), env_extra=None, timeout_s=60):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r12_") as td:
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


def _canonical_paths(data):
    rows = []
    for p in (data or {}).get("paths") or []:
        rows.append({
            "endpoint": p.get("endpoint"),
            "startpoint": p.get("startpoint"),
            "comb_fo4": p.get("comb_fo4"),
            "total_fo4": p.get("total_fo4"),
            "capped": p.get("capped"),
            "stages": p.get("stages"),
        })
    rows.sort(key=lambda r: (r["endpoint"] or "", r["comb_fo4"] or 0.0, r["startpoint"] or ""))
    return json.dumps(rows, sort_keys=True)


class PR2ReviewRound12Test(unittest.TestCase):
    def test_01_keep32_scoped_budget_nested_callcap_iter1100_and_runtime(self):
        with tempfile.TemporaryDirectory(prefix="lde_r12_k32_") as td:
            # (a) Unrollable loop after a CRC-64 depth-cap trip must match W=8 and hand-unrolled control.
            sv_later = _write_file(
                os.path.join(td, "k32a_later.sv"),
                "module top #(parameter int W=64)(\n"
                "  input logic [31:0] c0, a, input logic [W-1:0] d, output logic [31:0] y\n"
                ");\n"
                "  function automatic logic [31:0] f(input logic [31:0] c, input logic [W-1:0] x, input logic [31:0] z);\n"
                "    logic [31:0] r, t;\n"
                "    r = c; t = z;\n"
                "    for (int i = 0; i < W; i++)\n"
                "      r = {r[30:0], 1'b0} ^ ((r[31] ^ x[i]) ? 32'h04C11DB7 : 32'h0);\n"
                "    for (int j = 0; j < 8; j++) if (z[j]) t = t + c;\n"
                "    return t;\n"
                "  endfunction\n"
                "  assign y = f(c0, d, a);\n"
                "endmodule\n",
            )
            p_64, d_64, _ = _run_lde_json([sv_later], "top", timeout_s=20)
            self.assertEqual(p_64.returncode, 0, (p_64.stdout, p_64.stderr))
            self.assertAlmostEqual(_paths_by_ep(d_64)["top.y"]["comb_fo4"], 93.6, places=2)

            sv_w8 = _write_file(
                os.path.join(td, "k32a_w8.sv"),
                "module top #(parameter int W=8)(\n"
                "  input logic [31:0] c0, a, input logic [W-1:0] d, output logic [31:0] y\n"
                ");\n"
                "  function automatic logic [31:0] f(input logic [31:0] c, input logic [W-1:0] x, input logic [31:0] z);\n"
                "    logic [31:0] r, t;\n"
                "    r = c; t = z;\n"
                "    for (int i = 0; i < W; i++)\n"
                "      r = {r[30:0], 1'b0} ^ ((r[31] ^ x[i]) ? 32'h04C11DB7 : 32'h0);\n"
                "    for (int j = 0; j < 8; j++) if (z[j]) t = t + c;\n"
                "    return t;\n"
                "  endfunction\n"
                "  assign y = f(c0, d, a);\n"
                "endmodule\n",
            )
            p_w8, d_w8, _ = _run_lde_json([sv_w8], "top", timeout_s=20)
            self.assertEqual(p_w8.returncode, 0, (p_w8.stdout, p_w8.stderr))
            self.assertAlmostEqual(_paths_by_ep(d_w8)["top.y"]["comb_fo4"], 93.6, places=2)

            sv_hand = _write_file(
                os.path.join(td, "k32a_hand.sv"),
                "module top(input logic [31:0] c0, a, output logic [31:0] y);\n"
                "  function automatic logic [31:0] f(input logic [31:0] c, input logic [31:0] z);\n"
                "    logic [31:0] t;\n"
                "    t = z;\n"
                "    if (z[0]) t = t + c;\n"
                "    if (z[1]) t = t + c;\n"
                "    if (z[2]) t = t + c;\n"
                "    if (z[3]) t = t + c;\n"
                "    if (z[4]) t = t + c;\n"
                "    if (z[5]) t = t + c;\n"
                "    if (z[6]) t = t + c;\n"
                "    if (z[7]) t = t + c;\n"
                "    return t;\n"
                "  endfunction\n"
                "  assign y = f(c0, a);\n"
                "endmodule\n",
            )
            p_h, d_h, _ = _run_lde_json([sv_hand], "top", timeout_s=20)
            self.assertEqual(p_h.returncode, 0, (p_h.stdout, p_h.stderr))
            self.assertAlmostEqual(_paths_by_ep(d_h)["top.y"]["comb_fo4"], 93.6, places=2)

            # (b) Nested trip in first outer iteration keeps already-expanded outer state.
            sv_nest = _write_file(
                os.path.join(td, "k32b_nest.sv"),
                "module top(input logic [31:0] c0, a, input logic [63:0] d, output logic [31:0] y);\n"
                "  function automatic logic [31:0] f(input logic [31:0] c, input logic [63:0] x, input logic [31:0] z);\n"
                "    logic [31:0] r, t;\n"
                "    r = c; t = z;\n"
                "    for (int b = 0; b < 4; b++) begin\n"
                "      t = t * c;\n"
                "      for (int i = 0; i < 64; i++)\n"
                "        r = {r[30:0], 1'b0} ^ ((r[31] ^ x[i]) ? 32'h04C11DB7 : 32'h0);\n"
                "    end\n"
                "    return t ^ r;\n"
                "  endfunction\n"
                "  assign y = f(c0, d, a);\n"
                "endmodule\n",
            )
            p_n, d_n, _ = _run_lde_json([sv_nest], "top", timeout_s=20)
            self.assertEqual(p_n.returncode, 0, (p_n.stdout, p_n.stderr))
            self.assertGreaterEqual(_paths_by_ep(d_n)["top.y"]["comb_fo4"], 81.6)

            sv_nest_t = _write_file(
                os.path.join(td, "k32b_nest_t.sv"),
                "module top(input logic [31:0] c0, a, input logic [63:0] d, output logic [31:0] y);\n"
                "  function automatic logic [31:0] f(input logic [31:0] c, input logic [63:0] x, input logic [31:0] z);\n"
                "    logic [31:0] r, t;\n"
                "    r = c; t = z;\n"
                "    for (int b = 0; b < 4; b++) begin\n"
                "      t = t * c;\n"
                "      for (int i = 0; i < 64; i++)\n"
                "        r = {r[30:0], 1'b0} ^ ((r[31] ^ x[i]) ? 32'h04C11DB7 : 32'h0);\n"
                "    end\n"
                "    return t;\n"
                "  endfunction\n"
                "  assign y = f(c0, d, a);\n"
                "endmodule\n",
            )
            p_nt, d_nt, _ = _run_lde_json([sv_nest_t], "top", timeout_s=20)
            self.assertEqual(p_nt.returncode, 0, (p_nt.stdout, p_nt.stderr))
            self.assertAlmostEqual(_paths_by_ep(d_nt)["top.y"]["comb_fo4"], 80.0, places=2)

            # (c) Call cap must never replace a later call with a bare argument cover.
            sv_cc = _write_file(
                os.path.join(td, "k32c_callcap.sv"),
                "module top(input logic [31:0] c0, a, output logic [31:0] y);\n"
                "  function automatic logic [31:0] ab(input logic [31:0] x, z);\n"
                "    return x ^ z;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] mul(input logic [31:0] x, z);\n"
                "    return x * z;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f(input logic [31:0] c, z);\n"
                "    logic [31:0] t;\n"
                "    t = '0;\n"
                "    for (int i = 0; i < 32; i++)\n"
                "      for (int j = 0; j < 32; j++)\n"
                "        t[i] = t[i] ^ ab(c[i], z[j]);\n"
                "    return mul(c, z);\n"
                "  endfunction\n"
                "  assign y = f(c0, a);\n"
                "endmodule\n",
            )
            p_cc, d_cc, _ = _run_lde_json([sv_cc], "top", timeout_s=30)
            self.assertEqual(p_cc.returncode, 0, (p_cc.stdout, p_cc.stderr))
            self.assertAlmostEqual(_paths_by_ep(d_cc)["top.y"]["comb_fo4"], 20.0, places=2)

            # (d) 1024-iteration cap inside a function routes to conservative single walk (rc=0).
            sv_for1100 = _write_file(
                os.path.join(td, "k32d_for1100.sv"),
                "module top(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, z);\n"
                "    logic [31:0] r, t;\n"
                "    r = '0;\n"
                "    for (int i = 0; i < 1100; i++)\n"
                "      r[i%32] = r[i%32] | x[(i*7)%32];\n"
                "    t = r * z;\n"
                "    return t;\n"
                "  endfunction\n"
                "  assign y = f(a, b);\n"
                "endmodule\n",
            )
            p_f11, d_f11, _ = _run_lde_json([sv_for1100], "top", timeout_s=30)
            self.assertEqual(p_f11.returncode, 0, (p_f11.stdout, p_f11.stderr))
            self.assertGreaterEqual(_paths_by_ep(d_f11)["top.y"]["comb_fo4"], 21.6)

            sv_rep1100 = _write_file(
                os.path.join(td, "k32d_rep1100.sv"),
                "module top(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, z);\n"
                "    logic [31:0] r;\n"
                "    r = x;\n"
                "    repeat (1100) r = r ^ z;\n"
                "    return r * z;\n"
                "  endfunction\n"
                "  assign y = f(a, b);\n"
                "endmodule\n",
            )
            p_r11, d_r11, _ = _run_lde_json([sv_rep1100], "top", timeout_s=30)
            self.assertEqual(p_r11.returncode, 0, (p_r11.stdout, p_r11.stderr))
            self.assertGreaterEqual(_paths_by_ep(d_r11)["top.y"]["comb_fo4"], 21.6)

            # (e) CPU-time bounds on straight-line 128-call body and 64-bit scrambler.
            sv_st128 = _write_file(
                os.path.join(td, "k32e_straight128.sv"),
                "module top(input logic [31:0] c0, z, output logic [31:0] y);\n"
                "  function automatic logic [31:0] st(input logic [31:0] c, input logic x);\n"
                "    return {c[30:0], 1'b0} ^ ((c[31] ^ x) ? 32'h04C11DB7 : 32'h0);\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f(input logic [31:0] c0, input logic [31:0] z);\n"
                "    logic [31:0] c;\n"
                "    c = c0;\n"
                + "".join(f"    c = st(c, z[{i % 32}]);\n" for i in range(128))
                + "    return c;\n"
                "  endfunction\n"
                "  assign y = f(c0, z);\n"
                "endmodule\n",
            )
            p_st, d_st, cpu_st = _run_lde_json([sv_st128], "top", timeout_s=30)
            self.assertEqual(p_st.returncode, 0, (p_st.stdout, p_st.stderr))
            self.assertGreaterEqual(_paths_by_ep(d_st)["top.y"]["comb_fo4"], 150.0)
            self.assertLess(cpu_st, 4.0, f"straight128 CPU time {cpu_st:.2f}s >= 4.0s")

            sv_scram = _write_file(
                os.path.join(td, "k32e_scram64.sv"),
                "module top(input logic [63:0] x, input logic [57:0] s0, output logic [63:0] y);\n"
                "  function automatic logic [63:0] scram64(input logic [63:0] x, input logic [57:0] s0);\n"
                "    logic [57:0] s;\n"
                "    logic [63:0] o;\n"
                "    s = s0;\n"
                "    for (int i = 0; i < 64; i++) begin\n"
                "      o[i] = x[i] ^ s[38] ^ s[57];\n"
                "      s = {s[56:0], o[i]};\n"
                "    end\n"
                "    return o;\n"
                "  endfunction\n"
                "  assign y = scram64(x, s0);\n"
                "endmodule\n",
            )
            p_sc, d_sc, cpu_sc = _run_lde_json([sv_scram], "top", timeout_s=30)
            self.assertEqual(p_sc.returncode, 0, (p_sc.stdout, p_sc.stderr))
            self.assertGreaterEqual(_paths_by_ep(d_sc)["top.y"]["comb_fo4"], 150.0)
            self.assertLess(cpu_sc, 6.0, f"scram64 CPU time {cpu_sc:.2f}s >= 6.0s")

            # Wide shallow helper trips fn-inline-size (32768), followed by 128 straight-line st() calls.
            wide_terms = " | ".join(f"(a[{i % 32}] & b[{(i * 7) % 32}])" for i in range(150))
            sv_sz_st = _write_file(
                os.path.join(td, "k32e_size_then_st128.sv"),
                "module top(input logic [31:0] x, z, output logic [31:0] y);\n"
                "  function automatic logic [31:0] big_shallow(input logic [31:0] a, input logic [31:0] b);\n"
                f"    return {{31'd0, {wide_terms}}};\n"
                "  endfunction\n"
                "  function automatic logic [31:0] st(input logic [31:0] c, input logic b);\n"
                "    return {c[30:0], 1'b0} ^ ((c[31] ^ b) ? 32'h04C11DB7 : 32'h0);\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, input logic [31:0] z);\n"
                "    logic [31:0] c, w;\n"
                "    w = '0;\n"
                + "".join(f"    w = w | big_shallow(x, z ^ 32'd{i});\n" for i in range(18))
                + "    c = x;\n"
                + "".join(f"    c = st(c, z[{i % 32}]);\n" for i in range(128))
                + "    return c ^ w;\n"
                "  endfunction\n"
                "  assign y = f(x, z);\n"
                "endmodule\n",
            )
            p_ss, d_ss, cpu_ss = _run_lde_json([sv_sz_st], "top", timeout_s=30)
            self.assertEqual(p_ss.returncode, 0, (p_ss.stdout, p_ss.stderr))
            self.assertIn("kind=fn-inline-size", p_ss.stdout)
            self.assertGreaterEqual(_paths_by_ep(d_ss)["top.y"]["comb_fo4"], 150.0)
            m_depth = re.search(r"\[ASTDEPTH\] max node depth: (\d+)", p_ss.stdout + p_ss.stderr)
            self.assertIsNotNone(m_depth, (p_ss.stdout, p_ss.stderr))
            self.assertLessEqual(int(m_depth.group(1)), 450, f"ASTDEPTH={m_depth.group(1)} > 450")
            self.assertLess(cpu_ss, 10.0, f"size_then_st128 CPU time {cpu_ss:.2f}s >= 10.0s")
            self.assertNotIn("recursion_limit_hit", p_ss.stdout + p_ss.stderr)
            self.assertNotIn("[DEPTH-LIMIT]", p_ss.stdout + p_ss.stderr)

            # R3: self-dependent if predicate after fn-inline-size trip must stay shallow & fast.
            sv_if_dep = _write_file(
                os.path.join(td, "k32e_if_pred_dep128.sv"),
                "module top(input logic [31:0] x, z, output logic [31:0] y);\n"
                "  function automatic logic [31:0] big_shallow(input logic [31:0] a, input logic [31:0] b);\n"
                f"    return {{31'd0, {wide_terms}}};\n"
                "  endfunction\n"
                "  function automatic logic [31:0] st(input logic [31:0] c, input logic b);\n"
                "    return {c[30:0], 1'b0} ^ ((c[31] ^ b) ? 32'h04C11DB7 : 32'h0);\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, input logic [31:0] z);\n"
                "    logic [31:0] c, w;\n"
                "    w = '0;\n"
                + "".join(f"    w = w | big_shallow(x, z ^ 32'd{i});\n" for i in range(18))
                + "    c = x;\n"
                + "".join(
                    f"    if (c[{i % 32}] ^ z[{i % 32}]) c = st(c, z[{(i + 1) % 32}]);\n"
                    for i in range(128)
                )
                + "    return c ^ w;\n"
                "  endfunction\n"
                "  assign y = f(x, z);\n"
                "endmodule\n",
            )
            p_id, d_id, cpu_id = _run_lde_json([sv_if_dep], "top", timeout_s=30)
            self.assertEqual(p_id.returncode, 0, (p_id.stdout, p_id.stderr))
            self.assertIn("kind=fn-inline-size", p_id.stdout)
            self.assertGreaterEqual(_paths_by_ep(d_id)["top.y"]["comb_fo4"], 150.0)
            m_depth_id = re.search(r"\[ASTDEPTH\] max node depth: (\d+)", p_id.stdout + p_id.stderr)
            self.assertIsNotNone(m_depth_id, (p_id.stdout, p_id.stderr))
            self.assertLessEqual(int(m_depth_id.group(1)), 450, f"if_pred_dep128 ASTDEPTH={m_depth_id.group(1)} > 450")
            self.assertLess(cpu_id, 10.0, f"if_pred_dep128 CPU time {cpu_id:.2f}s >= 10.0s")
            self.assertNotIn("recursion_limit_hit", p_id.stdout + p_id.stderr)
            self.assertNotIn("[DEPTH-LIMIT]", p_id.stdout + p_id.stderr)

            # R3: self-dependent case selector after fn-inline-size trip must stay shallow & fast.
            sv_cs_dep = _write_file(
                os.path.join(td, "k32e_case_sel_dep128.sv"),
                "module top(input logic [31:0] x, z, output logic [31:0] y);\n"
                "  function automatic logic [31:0] big_shallow(input logic [31:0] a, input logic [31:0] b);\n"
                f"    return {{31'd0, {wide_terms}}};\n"
                "  endfunction\n"
                "  function automatic logic [31:0] st(input logic [31:0] c, input logic b);\n"
                "    return {c[30:0], 1'b0} ^ ((c[31] ^ b) ? 32'h04C11DB7 : 32'h0);\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, input logic [31:0] z);\n"
                "    logic [31:0] c, w;\n"
                "    w = '0;\n"
                + "".join(f"    w = w | big_shallow(x, z ^ 32'd{i});\n" for i in range(18))
                + "    c = x;\n"
                + "".join(
                    f"    case (c[{i % 30}+:2]) 2'd0: c = st(c, z[{i % 32}]); default: c = c ^ z; endcase\n"
                    for i in range(128)
                )
                + "    return c ^ w;\n"
                "  endfunction\n"
                "  assign y = f(x, z);\n"
                "endmodule\n",
            )
            p_cd, d_cd, cpu_cd = _run_lde_json([sv_cs_dep], "top", timeout_s=30)
            self.assertEqual(p_cd.returncode, 0, (p_cd.stdout, p_cd.stderr))
            self.assertIn("kind=fn-inline-size", p_cd.stdout)
            self.assertGreaterEqual(_paths_by_ep(d_cd)["top.y"]["comb_fo4"], 150.0)
            m_depth_cd = re.search(r"\[ASTDEPTH\] max node depth: (\d+)", p_cd.stdout + p_cd.stderr)
            self.assertIsNotNone(m_depth_cd, (p_cd.stdout, p_cd.stderr))
            self.assertLessEqual(int(m_depth_cd.group(1)), 450, f"case_sel_dep128 ASTDEPTH={m_depth_cd.group(1)} > 450")
            self.assertLess(cpu_cd, 10.0, f"case_sel_dep128 CPU time {cpu_cd:.2f}s >= 10.0s")
            self.assertNotIn("recursion_limit_hit", p_cd.stdout + p_cd.stderr)
            self.assertNotIn("[DEPTH-LIMIT]", p_cd.stdout + p_cd.stderr)

            # R3 (NOTE-B): size trip mid-loop followed by 128 st() calls in the same iteration.
            sv_loop_sz = _write_file(
                os.path.join(td, "k32e_size_in_loop_st128.sv"),
                "module top(input logic [31:0] x, z, output logic [31:0] y);\n"
                "  function automatic logic [31:0] big_shallow(input logic [31:0] a, input logic [31:0] b);\n"
                f"    return {{31'd0, {wide_terms}}};\n"
                "  endfunction\n"
                "  function automatic logic [31:0] st(input logic [31:0] c, input logic b);\n"
                "    return {c[30:0], 1'b0} ^ ((c[31] ^ b) ? 32'h04C11DB7 : 32'h0);\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, input logic [31:0] z);\n"
                "    logic [31:0] c, w;\n"
                "    w = '0; c = x;\n"
                "    for (int k = 0; k < 2; k++) begin\n"
                + "".join(f"      w = w | big_shallow(x, z ^ 32'd{i});\n" for i in range(18))
                + "".join(f"      c = st(c, z[{i % 32}]);\n" for i in range(128))
                + "    end\n"
                "    return c ^ w;\n"
                "  endfunction\n"
                "  assign y = f(x, z);\n"
                "endmodule\n",
            )
            p_ls, d_ls, cpu_ls = _run_lde_json([sv_loop_sz], "top", timeout_s=30)
            self.assertEqual(p_ls.returncode, 0, (p_ls.stdout, p_ls.stderr))
            self.assertIn("kind=fn-inline-size", p_ls.stdout)
            self.assertGreaterEqual(_paths_by_ep(d_ls)["top.y"]["comb_fo4"], 150.0)
            m_depth_ls = re.search(r"\[ASTDEPTH\] max node depth: (\d+)", p_ls.stdout + p_ls.stderr)
            self.assertIsNotNone(m_depth_ls, (p_ls.stdout, p_ls.stderr))
            self.assertLessEqual(int(m_depth_ls.group(1)), 450, f"size_in_loop_st128 ASTDEPTH={m_depth_ls.group(1)} > 450")
            self.assertLess(cpu_ls, 10.0, f"size_in_loop_st128 CPU time {cpu_ls:.2f}s >= 10.0s")
            self.assertNotIn("recursion_limit_hit", p_ls.stdout + p_ls.stderr)
            self.assertNotIn("[DEPTH-LIMIT]", p_ls.stdout + p_ls.stderr)

            # R3: deep predicate arrival time must be preserved on a shallow target.
            sv_pred_deep = _write_file(
                os.path.join(td, "k32e_if_pred_only_deep.sv"),
                "module top(input logic [31:0] x, z, output logic [31:0] y);\n"
                "  function automatic logic [31:0] big_shallow(input logic [31:0] a, input logic [31:0] b);\n"
                f"    return {{31'd0, {wide_terms}}};\n"
                "  endfunction\n"
                "  function automatic logic [31:0] st(input logic [31:0] c, input logic b);\n"
                "    return {c[30:0], 1'b0} ^ ((c[31] ^ b) ? 32'h04C11DB7 : 32'h0);\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, input logic [31:0] z);\n"
                "    logic [31:0] c, w, r;\n"
                "    w = '0;\n"
                + "".join(f"    w = w | big_shallow(x, z ^ 32'd{i});\n" for i in range(18))
                + "    c = x;\n"
                + "".join(f"    c = st(c, z[{i % 32}]);\n" for i in range(50))
                + "    if (c[0]) r = x; else r = z;\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(x, z);\n"
                "endmodule\n",
            )
            p_pd, d_pd, _ = _run_lde_json([sv_pred_deep], "top", timeout_s=30)
            self.assertEqual(p_pd.returncode, 0, (p_pd.stdout, p_pd.stderr))
            self.assertGreaterEqual(_paths_by_ep(d_pd)["top.y"]["comb_fo4"], 150.0)
            m_depth_pd = re.search(r"\[ASTDEPTH\] max node depth: (\d+)", p_pd.stdout + p_pd.stderr)
            self.assertIsNotNone(m_depth_pd, (p_pd.stdout, p_pd.stderr))
            self.assertLessEqual(int(m_depth_pd.group(1)), 450, f"if_pred_only_deep ASTDEPTH={m_depth_pd.group(1)} > 450")
            self.assertNotIn("recursion_limit_hit", p_pd.stdout + p_pd.stderr)
            self.assertNotIn("[DEPTH-LIMIT]", p_pd.stdout + p_pd.stderr)

            # R4: array-element straight-line recurrence after fn-inline-size trip.
            sv_arr_dep = _write_file(
                os.path.join(td, "k32e_arr_dep128.sv"),
                "module top(input logic [31:0] x, z, output logic [31:0] y);\n"
                "  function automatic logic [31:0] big_shallow(input logic [31:0] a, input logic [31:0] b);\n"
                f"    return {{31'd0, {wide_terms}}};\n"
                "  endfunction\n"
                "  function automatic logic [31:0] st(input logic [31:0] c, input logic b);\n"
                "    return {c[30:0], 1'b0} ^ ((c[31] ^ b) ? 32'h04C11DB7 : 32'h0);\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, input logic [31:0] z);\n"
                "    logic [31:0] c [2];\n"
                "    logic [31:0] w;\n"
                "    w = '0; c[0] = x; c[1] = z;\n"
                + "".join(f"    w = w | big_shallow(x, z ^ 32'd{i});\n" for i in range(18))
                + "".join(f"    c[0] = st(c[0], z[{i % 32}]);\n" for i in range(128))
                + "    return c[0] ^ w;\n"
                "  endfunction\n"
                "  assign y = f(x, z);\n"
                "endmodule\n",
            )
            p_ad, d_ad, cpu_ad = _run_lde_json([sv_arr_dep], "top", timeout_s=30)
            self.assertEqual(p_ad.returncode, 0, (p_ad.stdout, p_ad.stderr))
            self.assertIn("kind=fn-inline-size", p_ad.stdout)
            self.assertGreaterEqual(_paths_by_ep(d_ad)["top.y"]["comb_fo4"], 150.0)
            m_depth_ad = re.search(r"\[ASTDEPTH\] max node depth: (\d+)", p_ad.stdout + p_ad.stderr)
            self.assertIsNotNone(m_depth_ad, (p_ad.stdout, p_ad.stderr))
            self.assertLessEqual(int(m_depth_ad.group(1)), 450, f"arr_dep128 ASTDEPTH={m_depth_ad.group(1)} > 450")
            self.assertLess(cpu_ad, 10.0, f"arr_dep128 CPU time {cpu_ad:.2f}s >= 10.0s")
            self.assertNotIn("recursion_limit_hit", p_ad.stdout + p_ad.stderr)
            self.assertNotIn("[DEPTH-LIMIT]", p_ad.stdout + p_ad.stderr)

            # R4: struct-field straight-line recurrence after fn-inline-size trip.
            sv_struct_dep = _write_file(
                os.path.join(td, "k32e_struct_st128.sv"),
                "module top(input logic [31:0] x, z, output logic [31:0] y);\n"
                "  typedef struct packed { logic [31:0] p; logic [31:0] q; } pair_t;\n"
                "  function automatic logic [31:0] big_shallow(input logic [31:0] a, input logic [31:0] b);\n"
                f"    return {{31'd0, {wide_terms}}};\n"
                "  endfunction\n"
                "  function automatic logic [31:0] st(input logic [31:0] c, input logic b);\n"
                "    return {c[30:0], 1'b0} ^ ((c[31] ^ b) ? 32'h04C11DB7 : 32'h0);\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, input logic [31:0] z);\n"
                "    pair_t c;\n"
                "    logic [31:0] w;\n"
                "    w = '0; c.p = x; c.q = z;\n"
                + "".join(f"    w = w | big_shallow(x, z ^ 32'd{i});\n" for i in range(18))
                + "".join(f"    c.p = st(c.p, z[{i % 32}]);\n" for i in range(128))
                + "    return c.p ^ w;\n"
                "  endfunction\n"
                "  assign y = f(x, z);\n"
                "endmodule\n",
            )
            p_sd, d_sd, cpu_sd = _run_lde_json([sv_struct_dep], "top", timeout_s=30)
            self.assertEqual(p_sd.returncode, 0, (p_sd.stdout, p_sd.stderr))
            self.assertIn("kind=fn-inline-size", p_sd.stdout)
            self.assertGreaterEqual(_paths_by_ep(d_sd)["top.y"]["comb_fo4"], 150.0)
            m_depth_sd = re.search(r"\[ASTDEPTH\] max node depth: (\d+)", p_sd.stdout + p_sd.stderr)
            self.assertIsNotNone(m_depth_sd, (p_sd.stdout, p_sd.stderr))
            self.assertLessEqual(int(m_depth_sd.group(1)), 450, f"struct_st128 ASTDEPTH={m_depth_sd.group(1)} > 450")
            self.assertLess(cpu_sd, 10.0, f"struct_st128 CPU time {cpu_sd:.2f}s >= 10.0s")
            self.assertNotIn("recursion_limit_hit", p_sd.stdout + p_sd.stderr)
            self.assertNotIn("[DEPTH-LIMIT]", p_sd.stdout + p_sd.stderr)

            # R4: unrelated deep locals must not pollute shallow predicates or struct siblings.
            sv_w_ctrl = _write_file(
                os.path.join(td, "k32e_w_only_ctrl.sv"),
                "module top(input logic [31:0] x, z, output logic [31:0] y);\n"
                "  function automatic logic [31:0] big_shallow(input logic [31:0] a, input logic [31:0] b);\n"
                f"    return {{31'd0, {wide_terms}}};\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, input logic [31:0] z);\n"
                "    logic [31:0] w, r;\n"
                "    w = '0;\n"
                + "".join(f"    w = w | big_shallow(x, z ^ 32'd{i});\n" for i in range(18))
                + "    if (w[0]) r = x; else r = z;\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(x, z);\n"
                "endmodule\n",
            )
            sv_pollute = _write_file(
                os.path.join(td, "k32e_no_unrelated_deep_pollution.sv"),
                "module top(input logic [31:0] x, z, output logic [31:0] y);\n"
                "  function automatic logic [31:0] big_shallow(input logic [31:0] a, input logic [31:0] b);\n"
                f"    return {{31'd0, {wide_terms}}};\n"
                "  endfunction\n"
                "  function automatic logic [31:0] st(input logic [31:0] c, input logic b);\n"
                "    return {c[30:0], 1'b0} ^ ((c[31] ^ b) ? 32'h04C11DB7 : 32'h0);\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, input logic [31:0] z);\n"
                "    logic [31:0] c, w, r;\n"
                "    w = '0;\n"
                + "".join(f"    w = w | big_shallow(x, z ^ 32'd{i});\n" for i in range(18))
                + "    c = x;\n"
                + "".join(f"    c = st(c, z[{i % 32}]);\n" for i in range(50))
                + "    if (w[0]) r = x; else r = z;\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(x, z);\n"
                "endmodule\n",
            )
            p_wc, d_wc, _ = _run_lde_json([sv_w_ctrl], "top", timeout_s=30)
            p_pl, d_pl, _ = _run_lde_json([sv_pollute], "top", timeout_s=30)
            self.assertEqual(p_wc.returncode, 0, (p_wc.stdout, p_wc.stderr))
            self.assertEqual(p_pl.returncode, 0, (p_pl.stdout, p_pl.stderr))
            fo4_wc = _paths_by_ep(d_wc)["top.y"]["comb_fo4"]
            fo4_pl = _paths_by_ep(d_pl)["top.y"]["comb_fo4"]
            self.assertLessEqual(fo4_wc, 20.0)
            self.assertAlmostEqual(fo4_pl, fo4_wc, places=2)

            sv_sib = _write_file(
                os.path.join(td, "k32e_struct_sibling_iso.sv"),
                "module top(input logic [31:0] x, z, output logic [31:0] y);\n"
                "  typedef struct packed { logic [31:0] p; logic [31:0] q; } pair_t;\n"
                "  function automatic logic [31:0] big_shallow(input logic [31:0] a, input logic [31:0] b);\n"
                f"    return {{31'd0, {wide_terms}}};\n"
                "  endfunction\n"
                "  function automatic logic [31:0] st(input logic [31:0] c, input logic b);\n"
                "    return {c[30:0], 1'b0} ^ ((c[31] ^ b) ? 32'h04C11DB7 : 32'h0);\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, input logic [31:0] z);\n"
                "    pair_t c;\n"
                "    logic [31:0] w, r;\n"
                "    w = '0; c.p = x; c.q = z;\n"
                + "".join(f"    w = w | big_shallow(x, z ^ 32'd{i});\n" for i in range(18))
                + "".join(f"    c.p = st(c.p, z[{i % 32}]);\n" for i in range(50))
                + "    r = c.q ^ x;\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(x, z);\n"
                "endmodule\n",
            )
            p_sb, d_sb, _ = _run_lde_json([sv_sib], "top", timeout_s=30)
            self.assertEqual(p_sb.returncode, 0, (p_sb.stdout, p_sb.stderr))
            self.assertLess(_paths_by_ep(d_sb)["top.y"]["comb_fo4"], 20.0)

            # R5: packed-struct field vs bit-range / dynamic-bit select aliasing after trip.
            sv_sp_xor = _write_file(
                os.path.join(td, "k32e_struct_p_deep_self_range_xor128.sv"),
                "module top(input logic [31:0] x, z, output logic [31:0] y);\n"
                "  typedef struct packed { logic [31:0] p; logic [31:0] q; } pair_t;\n"
                "  function automatic logic [31:0] big_shallow(input logic [31:0] a, input logic [31:0] b);\n"
                f"    return {{31'd0, {wide_terms}}};\n"
                "  endfunction\n"
                "  function automatic logic [31:0] st(input logic [31:0] c, input logic b);\n"
                "    return {c[30:0], 1'b0} ^ ((c[31] ^ b) ? 32'h04C11DB7 : 32'h0);\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, input logic [31:0] z);\n"
                "    pair_t c;\n"
                "    logic [31:0] w;\n"
                "    w = '0; c.p = x; c.q = z;\n"
                + "".join(f"    w = w | big_shallow(x, z ^ 32'd{i});\n" for i in range(18))
                + "".join(f"    c.p = st(c.p, z[{i % 32}]);\n" for i in range(50))
                + "".join(
                    f"    c.q = st(c[63:32], z[{i % 32}]); c.p = c[31:0] ^ z;\n"
                    for i in range(128)
                )
                + "    return c.q ^ c.p ^ w;\n"
                "  endfunction\n"
                "  assign y = f(x, z);\n"
                "endmodule\n",
            )
            p_sx, d_sx, cpu_sx = _run_lde_json([sv_sp_xor], "top", timeout_s=30)
            self.assertEqual(p_sx.returncode, 0, (p_sx.stdout, p_sx.stderr))
            self.assertGreaterEqual(_paths_by_ep(d_sx)["top.y"]["comb_fo4"], 150.0)
            m_depth_sx = re.search(r"\[ASTDEPTH\] max node depth: (\d+)", p_sx.stdout + p_sx.stderr)
            self.assertIsNotNone(m_depth_sx, (p_sx.stdout, p_sx.stderr))
            self.assertLessEqual(int(m_depth_sx.group(1)), 450, f"sp_xor128 ASTDEPTH={m_depth_sx.group(1)} > 450")
            self.assertLess(cpu_sx, 10.0, f"sp_xor128 CPU time {cpu_sx:.2f}s >= 10.0s")
            self.assertNotIn("recursion_limit_hit", p_sx.stdout + p_sx.stderr)
            self.assertNotIn("[DEPTH-LIMIT]", p_sx.stdout + p_sx.stderr)

            sv_sr_p = _write_file(
                os.path.join(td, "k32e_struct_rng_deep_from_p50.sv"),
                "module top(input logic [31:0] x, z, output logic [31:0] y);\n"
                "  typedef struct packed { logic [31:0] p; logic [31:0] q; } pair_t;\n"
                "  function automatic logic [31:0] big_shallow(input logic [31:0] a, input logic [31:0] b);\n"
                f"    return {{31'd0, {wide_terms}}};\n"
                "  endfunction\n"
                "  function automatic logic [31:0] st(input logic [31:0] c, input logic b);\n"
                "    return {c[30:0], 1'b0} ^ ((c[31] ^ b) ? 32'h04C11DB7 : 32'h0);\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, input logic [31:0] z);\n"
                "    pair_t c;\n"
                "    logic [31:0] w;\n"
                "    w = '0; c.p = x; c.q = z;\n"
                + "".join(f"    w = w | big_shallow(x, z ^ 32'd{i});\n" for i in range(18))
                + "".join(f"    c[63:32] = st(c[63:32], z[{i % 32}]);\n" for i in range(50))
                + "".join(f"    c[31:0] = st(c.p, z[{i % 32}]);\n" for i in range(50))
                + "    return c[31:0] ^ w;\n"
                "  endfunction\n"
                "  assign y = f(x, z);\n"
                "endmodule\n",
            )
            p_rp, d_rp, cpu_rp = _run_lde_json([sv_sr_p], "top", timeout_s=30)
            self.assertEqual(p_rp.returncode, 0, (p_rp.stdout, p_rp.stderr))
            self.assertGreaterEqual(_paths_by_ep(d_rp)["top.y"]["comb_fo4"], 150.0)
            m_depth_rp = re.search(r"\[ASTDEPTH\] max node depth: (\d+)", p_rp.stdout + p_rp.stderr)
            self.assertIsNotNone(m_depth_rp, (p_rp.stdout, p_rp.stderr))
            self.assertLessEqual(int(m_depth_rp.group(1)), 450, f"rng_from_p50 ASTDEPTH={m_depth_rp.group(1)} > 450")
            self.assertLess(cpu_rp, 10.0, f"rng_from_p50 CPU time {cpu_rp:.2f}s >= 10.0s")
            self.assertNotIn("recursion_limit_hit", p_rp.stdout + p_rp.stderr)
            self.assertNotIn("[DEPTH-LIMIT]", p_rp.stdout + p_rp.stderr)

            sv_sp_dyn = _write_file(
                os.path.join(td, "k32e_struct_p_deep_dyn_idx50.sv"),
                "module top(input logic [31:0] x, z, input logic [5:0] sel, output logic [31:0] y);\n"
                "  typedef struct packed { logic [31:0] p; logic [31:0] q; } pair_t;\n"
                "  function automatic logic [31:0] big_shallow(input logic [31:0] a, input logic [31:0] b);\n"
                f"    return {{31'd0, {wide_terms}}};\n"
                "  endfunction\n"
                "  function automatic logic [31:0] st(input logic [31:0] c, input logic b);\n"
                "    return {c[30:0], 1'b0} ^ ((c[31] ^ b) ? 32'h04C11DB7 : 32'h0);\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, input logic [31:0] z, input logic [5:0] sel);\n"
                "    pair_t c;\n"
                "    logic [31:0] w;\n"
                "    w = '0; c.p = x; c.q = z;\n"
                + "".join(f"    w = w | big_shallow(x, z ^ 32'd{i});\n" for i in range(18))
                + "".join(f"    c.p = st(c.p, z[{i % 32}]);\n" for i in range(50))
                + "".join(f"    c.q = st({{31'd0, c[sel]}}, z[{i % 32}]);\n" for i in range(50))
                + "    return c.q ^ w;\n"
                "  endfunction\n"
                "  assign y = f(x, z, sel);\n"
                "endmodule\n",
            )
            p_dy, d_dy, cpu_dy = _run_lde_json([sv_sp_dyn], "top", timeout_s=30)
            self.assertEqual(p_dy.returncode, 0, (p_dy.stdout, p_dy.stderr))
            self.assertGreaterEqual(_paths_by_ep(d_dy)["top.y"]["comb_fo4"], 150.0)
            m_depth_dy = re.search(r"\[ASTDEPTH\] max node depth: (\d+)", p_dy.stdout + p_dy.stderr)
            self.assertIsNotNone(m_depth_dy, (p_dy.stdout, p_dy.stderr))
            self.assertLessEqual(int(m_depth_dy.group(1)), 450, f"dyn_idx50 ASTDEPTH={m_depth_dy.group(1)} > 450")
            self.assertLess(cpu_dy, 10.0, f"dyn_idx50 CPU time {cpu_dy:.2f}s >= 10.0s")
            self.assertNotIn("recursion_limit_hit", p_dy.stdout + p_dy.stderr)
            self.assertNotIn("[DEPTH-LIMIT]", p_dy.stdout + p_dy.stderr)

            # R4/R5 unit checks (isolated subprocess so test module keeps zero top-level src imports).
            unit_code = (
                "import sys; sys.path.insert(0, %r)\n"
                "import ast_extract as ae, const_eval as ce\n"
                "sc = {'kind': 'ScopedName', 'left': {'kind': 'IdentifierName', 'identifier': {'text': 'c'}},"
                "      'right': {'kind': 'IdentifierName', 'identifier': {'text': 'p'}}}\n"
                "assert ae._node_mentions_any_name(sc, {'c.p'}) is True\n"
                "assert ae._node_mentions_any_name(sc, {'c.q'}) is False\n"
                "ar = {'kind': 'IdentifierSelectName', 'identifier': {'text': 'c'},"
                "      'selectors': [{'kind': 'BitSelect', 'expr': {'kind': 'IntegerLiteralExpression',"
                "                    'literal': {'kind': 'IntegerLiteral', 'text': '0'}}}]}\n"
                "assert ae._node_mentions_any_name(ar, {'c[0]'}) is True\n"
                "assert ae._node_mentions_any_name(ar, {'c[1]'}) is False\n"
                "rng = {'kind': 'IdentifierSelectName', 'identifier': {'text': 'c'},"
                "       'selectors': [{'kind': 'SimpleRangeSelect',"
                "                      'left': {'kind': 'IntegerLiteralExpression', 'literal': {'kind': 'IntegerLiteral', 'text': '63'}},"
                "                      'right': {'kind': 'IntegerLiteralExpression', 'literal': {'kind': 'IntegerLiteral', 'text': '32'}}}]}\n"
                "idx_n = {'kind': 'IdentifierSelectName', 'identifier': {'text': 'c'},"
                "         'selectors': [{'kind': 'BitSelect', 'expr': {'kind': 'IdentifierName', 'identifier': {'text': 'idx'}}}]}\n"
                "ot_rng = {'kind': 'ScopedName', 'left': {'kind': 'IdentifierName', 'identifier': {'text': 'ot'}},"
                "          'right': {'kind': 'IdentifierSelectName', 'identifier': {'text': 'in'},"
                "                    'selectors': rng['selectors']}}\n"
                "ot_p = {'kind': 'ScopedName',"
                "        'left': {'kind': 'ScopedName', 'left': {'kind': 'IdentifierName', 'identifier': {'text': 'ot'}},"
                "                 'right': {'kind': 'IdentifierName', 'identifier': {'text': 'in'}}},"
                "        'right': {'kind': 'IdentifierName', 'identifier': {'text': 'p'}}}\n"
                "assert ae._mentioned_local_keys(rng, {'c.p'}) == {'c.p'}\n"
                "assert ae._mentioned_local_keys(sc, {'c[63:32]'}) == {'c[63:32]'}\n"
                "assert ae._mentioned_local_keys(ar, {'c.p'}) == {'c.p'}\n"
                "assert ae._mentioned_local_keys(idx_n, {'c.p'}) == {'c.p'}\n"
                "assert ae._mentioned_local_keys(ot_rng, {'ot.in.p'}) == {'ot.in.p'}\n"
                "assert ae._mentioned_local_keys(ot_p, {'ot.in[63:32]'}) == {'ot.in[63:32]'}\n"
                "assert ae._diverging_dot_bracket_alias('c.p', 'c.q') is False\n"
                "assert ae._diverging_dot_bracket_alias('ot.in.p', 'ot.in.q') is False\n"
                "assert ae._diverging_dot_bracket_alias('c[0].p', 'c[1][63:32]') is False\n"
                "assert ae._diverging_dot_bracket_alias('c.foo.p', 'c.foo_bar[0]') is False\n"
                "b = ae._make_dag_budget()\n"
                "b[2] = ('fn-inline-size', b[3])\n"
                "lv = {}\n"
                "for nm in ('a1', 'a2', 'a3', 'a4', 'zc'):\n"
                "    d = {'kind': 'IdentifierName', 'identifier': {'text': nm}}\n"
                "    lv[nm] = d\n"
                "    b[4][id(d)] = (d, b[5], True)\n"
                "zc_ref = {'kind': 'IdentifierName', 'identifier': {'text': 'zc'}}\n"
                "sh, extra = ae._eval_cond_expr_inline(zc_ref, lv, {}, [{}, {}, None], {}, {}, {}, {}, {}, {}, {}, b)\n"
                "assert len(extra) == 1 and extra[0] is lv['zc'], (len(extra), extra)\n"
                "cov = ae._merge_post_trip_cover(None, sh, b, extra_deep=extra, force_deep=True)\n"
                "arms = cov.get('arms', [cov])\n"
                "assert any(a is lv['zc'] for a in arms), arms\n"
                "big_cast = {'kind': 'CastExpression',"
                "            'left': {'kind': 'IntegerLiteralExpression', 'literal': {'kind': 'IntegerLiteral', 'text': '100000'}},"
                "            'expr': {'kind': 'IntegerLiteralExpression', 'literal': {'kind': 'IntegerLiteral', 'text': '1'}}}\n"
                "assert ce._eval_const_int(big_cast) is None\n"
            ) % (SRC,)
            p_u = subprocess.run(
                [sys.executable, "-B", "-c", unit_code],
                cwd=ROOT, capture_output=True, text=True, timeout=20,
            )
            self.assertEqual(p_u.returncode, 0, (p_u.stdout, p_u.stderr))

            # Negative control: always_comb 1100-iter loop remains rc=2 (Ruling 1 is fn-inline only).
            sv_ac1100 = _write_file(
                os.path.join(td, "k32d_ac1100.sv"),
                "module top(input logic [31:0] x, output logic [31:0] r);\n"
                "  always_comb begin\n"
                "    r = '0;\n"
                "    for (int i = 0; i < 1100; i++)\n"
                "      r[i%32] = r[i%32] | x[(i*7)%32];\n"
                "  end\n"
                "endmodule\n",
            )
            p_ac, _, _ = _run_lde_json([sv_ac1100], "top", timeout_s=30)
            self.assertEqual(p_ac.returncode, 2, (p_ac.stdout, p_ac.stderr))

    def test_02_keep34_else_arm_optional_writes_and_cache(self):
        with tempfile.TemporaryDirectory(prefix="lde_r12_k34_") as td:
            variants = {
                "final_else": (
                    "t = u; if (en) t[2] = d; else t[1] = a;"
                ),
                "else_after_elseif": (
                    "t = u; if (en) t[2] = d; else if (s[0]) t[3] = a; else t[1] = a;"
                ),
                "else_for": (
                    "t = u; if (en) t[2] = d; else for (int i = 0; i < 2; i++) t[i] = a;"
                ),
                "prior_if_and_else": (
                    "t = u; if (s[0]) t[0] = d; if (en) t[2] = d; else t[1] = a;"
                ),
            }
            first_sv = None
            for label, body in variants.items():
                sv = _write_file(
                    os.path.join(td, f"k34_{label}.sv"),
                    "module top(input logic en, input logic [1:0] s, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                    "  logic [31:0] u [4], t [4], m;\n"
                    "  assign m = a * b;\n"
                    "  for (genvar g = 0; g < 4; g++) begin : L assign u[g] = m; end\n"
                    f"  always_comb begin {body} end\n"
                    "  assign y = {24'd0, t[1][7:0]} ^ a;\n"
                    "endmodule\n",
                )
                if first_sv is None:
                    first_sv = sv
                p, d, _ = _run_lde_json([sv], "top", timeout_s=20)
                self.assertEqual(p.returncode, 0, (label, p.stdout, p.stderr))
                self.assertAlmostEqual(_paths_by_ep(d)["top.y"]["comb_fo4"], 21.6, places=2, msg=label)

            # Full-coverage negative control: both arms overwrite t[1].
            sv_full = _write_file(
                os.path.join(td, "k34_full.sv"),
                "module top(input logic en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] u [4], t [4], m;\n"
                "  assign m = a * b;\n"
                "  for (genvar g = 0; g < 4; g++) begin : L assign u[g] = m; end\n"
                "  always_comb begin t = u; if (en) t[1] = d; else t[1] = a; end\n"
                "  assign y = {24'd0, t[1][7:0]} ^ a;\n"
                "endmodule\n",
            )
            p_f, d_f, _ = _run_lde_json([sv_full], "top", timeout_s=20)
            self.assertEqual(p_f.returncode, 0, (p_f.stdout, p_f.stderr))
            self.assertLess(_paths_by_ep(d_f)["top.y"]["comb_fo4"], 10.0)

            # Tier-3 cache invalidation: warm cached run matches cold run.
            cpath = os.path.join(td, "k34.cache")
            p_c1, d_c1, _ = _run_lde_json([first_sv], "top", extra_args=["--cache", cpath], timeout_s=20)
            p_c2, d_c2, _ = _run_lde_json([first_sv], "top", extra_args=["--cache", cpath], timeout_s=20)
            self.assertEqual(p_c1.returncode, 0)
            self.assertEqual(p_c2.returncode, 0)
            self.assertEqual(_canonical_paths(d_c1), _canonical_paths(d_c2))

    def test_03_keep33_packed_struct_field_vs_range_and_cache(self):
        with tempfile.TemporaryDirectory(prefix="lde_r12_k33_") as td:
            sv_fwd = _write_file(
                os.path.join(td, "k33_fwd.sv"),
                "typedef struct packed {logic [15:0] f; logic [15:0] g;} st;\n"
                "module top(input logic en, input logic [31:0] a, b, d,\n"
                "           output logic [31:0] y_hi, y_ctl, y_other_idx, y_other_fld);\n"
                "  st t [4];\n"
                "  logic [31:0] m; assign m = a * b;\n"
                "  always_comb begin\n"
                "    for (int i = 0; i < 4; i++) t[i] = d;\n"
                "    if (en) t[2].f = m[15:0];\n"
                "  end\n"
                "  assign y_hi = {16'd0, t[2][31:16]} ^ a;\n"
                "  assign y_ctl = {16'd0, t[2].f} ^ a;\n"
                "  assign y_other_idx = {16'd0, t[3][31:16]} ^ a;\n"
                "  assign y_other_fld = {16'd0, t[2].g} ^ a;\n"
                "endmodule\n",
            )
            p1, d1, _ = _run_lde_json([sv_fwd], "top", timeout_s=20)
            self.assertEqual(p1.returncode, 0, (p1.stdout, p1.stderr))
            ep1 = _paths_by_ep(d1)
            self.assertAlmostEqual(ep1["top.y_hi"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(ep1["top.y_ctl"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(ep1["top.y_other_idx"]["comb_fo4"], 1.6, places=2)
            self.assertAlmostEqual(ep1["top.y_other_fld"]["comb_fo4"], 1.6, places=2)

            sv_rev = _write_file(
                os.path.join(td, "k33_rev.sv"),
                "typedef struct packed {logic [15:0] f; logic [15:0] g;} st;\n"
                "module top(input logic en, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  st t [4];\n"
                "  logic [31:0] m; assign m = a * b;\n"
                "  always_comb begin\n"
                "    for (int i = 0; i < 4; i++) t[i] = d;\n"
                "    if (en) t[2][31:16] = m[15:0];\n"
                "  end\n"
                "  assign y = {16'd0, t[2].f} ^ a;\n"
                "endmodule\n",
            )
            p2, d2, _ = _run_lde_json([sv_rev], "top", timeout_s=20)
            self.assertEqual(p2.returncode, 0, (p2.stdout, p2.stderr))
            self.assertAlmostEqual(_paths_by_ep(d2)["top.y"]["comb_fo4"], 21.6, places=2)

            cpath = os.path.join(td, "k33.cache")
            pc1, dc1, _ = _run_lde_json([sv_fwd], "top", extra_args=["--cache", cpath], timeout_s=20)
            pc2, dc2, _ = _run_lde_json([sv_fwd], "top", extra_args=["--cache", cpath], timeout_s=20)
            self.assertEqual(pc1.returncode, 0)
            self.assertEqual(pc2.returncode, 0)
            self.assertEqual(_canonical_paths(dc1), _canonical_paths(dc2))

    def test_04_keep35_struct_and_array_locals_in_functions(self):
        with tempfile.TemporaryDirectory(prefix="lde_r12_k35_") as td:
            sv_struct = _write_file(
                os.path.join(td, "k35_struct.sv"),
                "typedef struct packed {logic [15:0] p; logic [15:0] q;} st;\n"
                "module top(input logic [31:0] a, b, d, input logic k, output logic [31:0] y);\n"
                "  logic [31:0] m; assign m = a * b;\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, z, input logic k);\n"
                "    st r;\n"
                "    r = z;\n"
                "    if (k) r.p = x[15:0];\n"
                "    r = {r[30:0], 1'b0};\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(m, d, k);\n"
                "endmodule\n",
            )
            p_s, d_s, _ = _run_lde_json([sv_struct], "top", timeout_s=20)
            self.assertEqual(p_s.returncode, 0, (p_s.stdout, p_s.stderr))
            self.assertAlmostEqual(_paths_by_ep(d_s)["top.y"]["comb_fo4"], 21.7, places=2)

            sv_arr = _write_file(
                os.path.join(td, "k35_arr.sv"),
                "module top(input logic [31:0] a, b, input logic [1:0] k, output logic [31:0] y);\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, input logic [1:0] k);\n"
                "    logic [31:0] c [4];\n"
                "    for (int j = 0; j < 4; j++) c[j] = '0;\n"
                "    c[k] = x;\n"
                "    return c[0] ^ c[1] ^ c[2] ^ c[3];\n"
                "  endfunction\n"
                "  assign y = f(a * b, k);\n"
                "endmodule\n",
            )
            p_a, d_a, _ = _run_lde_json([sv_arr], "top", timeout_s=20)
            self.assertEqual(p_a.returncode, 0, (p_a.stdout, p_a.stderr))
            self.assertGreaterEqual(_paths_by_ep(d_a)["top.y"]["comb_fo4"], 20.0)

            sv_cancel = _write_file(
                os.path.join(td, "k35_cancel.sv"),
                "module top(input logic [31:0] a, b, input logic [1:0] k, output logic [31:0] y);\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, input logic [1:0] k);\n"
                "    logic [31:0] c [4];\n"
                "    for (int j = 0; j < 4; j++) c[j] = '0;\n"
                "    c[k] = x;\n"
                "    return c[0] ^ c[0];\n"
                "  endfunction\n"
                "  assign y = f(a * b, k);\n"
                "endmodule\n",
            )
            p_c, d_c, _ = _run_lde_json([sv_cancel], "top", timeout_s=20)
            self.assertEqual(p_c.returncode, 0, (p_c.stdout, p_c.stderr))
            self.assertNotIn("top.y", _paths_by_ep(d_c))

            sv_c01 = _write_file(
                os.path.join(td, "k35_c01.sv"),
                "module top(input logic [31:0] a, b, input logic [1:0] k, output logic [31:0] y);\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, input logic [1:0] k);\n"
                "    logic [31:0] c [4];\n"
                "    for (int j = 0; j < 4; j++) c[j] = '0;\n"
                "    c[k] = x;\n"
                "    return c[0] ^ c[1];\n"
                "  endfunction\n"
                "  assign y = f(a * b, k);\n"
                "endmodule\n",
            )
            p_01, d_01, _ = _run_lde_json([sv_c01], "top", timeout_s=20)
            self.assertEqual(p_01.returncode, 0, (p_01.stdout, p_01.stderr))
            self.assertGreaterEqual(_paths_by_ep(d_01)["top.y"]["comb_fo4"], 20.0)

            sv_scoped_a = _write_file(
                os.path.join(td, "k35_scoped_a.sv"),
                "typedef struct packed { logic [3:0][31:0] a; } st_t;\n"
                "module top(input logic [31:0] x0, x1, input logic [1:0] k,\n"
                "           output logic [31:0] y, y_cancel);\n"
                "  function automatic logic [31:0] f_ab(input logic [31:0] x, input logic [1:0] k);\n"
                "    st_t s;\n"
                "    for (int j = 0; j < 4; j++) s.a[j] = '0;\n"
                "    s.a[k] = x;\n"
                "    return s.a[0] ^ s.a[1];\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_aa(input logic [31:0] x, input logic [1:0] k);\n"
                "    st_t s;\n"
                "    for (int j = 0; j < 4; j++) s.a[j] = '0;\n"
                "    s.a[k] = x;\n"
                "    return s.a[0] ^ s.a[0];\n"
                "  endfunction\n"
                "  assign y = f_ab(x0 * x1, k);\n"
                "  assign y_cancel = f_aa(x0 * x1, k);\n"
                "endmodule\n",
            )
            psa, dsa, _ = _run_lde_json([sv_scoped_a], "top", timeout_s=20)
            self.assertEqual(psa.returncode, 0, (psa.stdout, psa.stderr))
            eps_sa = _paths_by_ep(dsa)
            self.assertGreaterEqual(eps_sa["top.y"]["comb_fo4"], 20.0)
            self.assertNotIn("top.y_cancel", eps_sa)

            sv_scoped_b = _write_file(
                os.path.join(td, "k35_scoped_b.sv"),
                "typedef struct packed { logic [15:0] f; logic [15:0] g; } inner_t;\n"
                "module top(input logic [31:0] a, b, d, z, input logic e,\n"
                "           output logic [15:0] y_f_cond, y_f_base, y_scalar);\n"
                "  logic [31:0] m; assign m = a * b;\n"
                "  function automatic logic [15:0] f_cond(input logic [31:0] x, zz, input logic en);\n"
                "    inner_t r [4];\n"
                "    r[2][31:16] = x[15:0];\n"
                "    if (en) r[2].f = zz[15:0];\n"
                "    return r[2].f;\n"
                "  endfunction\n"
                "  function automatic logic [15:0] f_base(input logic [31:0] x, dd);\n"
                "    inner_t r [4];\n"
                "    r[2] = dd;\n"
                "    r[2][31:16] = x[15:0];\n"
                "    return r[2].f;\n"
                "  endfunction\n"
                "  function automatic logic [15:0] f_scalar(input logic [31:0] x, dd);\n"
                "    inner_t r;\n"
                "    r = dd;\n"
                "    r[31:16] = x[15:0];\n"
                "    return r.f;\n"
                "  endfunction\n"
                "  assign y_f_cond = f_cond(m, z, e);\n"
                "  assign y_f_base = f_base(m, d);\n"
                "  assign y_scalar = f_scalar(m, d);\n"
                "endmodule\n",
            )
            psb, dsb, _ = _run_lde_json([sv_scoped_b], "top", timeout_s=20)
            self.assertEqual(psb.returncode, 0, (psb.stdout, psb.stderr))
            eps_sb = _paths_by_ep(dsb)
            self.assertGreaterEqual(eps_sb["top.y_f_cond"]["comb_fo4"], 20.0)
            self.assertGreaterEqual(eps_sb["top.y_f_base"]["comb_fo4"], 20.0)
            self.assertGreaterEqual(eps_sb["top.y_scalar"]["comb_fo4"], 20.0)

    def test_05_keep36_and_keep38_multi_xor_and_shift_xor_recurrences(self):
        with tempfile.TemporaryDirectory(prefix="lde_r12_k36_38_") as td:
            for idx, stmt in enumerate((
                "y = y ^ t ^ en;",
                "y = y ^ d[i] ^ en;",
                "y = t ^ en ^ y;",
            )):
                sv = _write_file(
                    os.path.join(td, f"k36_{idx}.sv"),
                    "module top(input logic [63:0] d, input logic en, output logic y);\n"
                    "  logic t;\n"
                    "  always_comb begin\n"
                    "    y = 1'b0;\n"
                    "    for (int i = 0; i < 8; i++) begin\n"
                    "      t = d[8*i] & d[8*i+1];\n"
                    f"      {stmt}\n"
                    "    end\n"
                    "  end\n"
                    "endmodule\n",
                )
                p, d, _ = _run_lde_json([sv], "top", timeout_s=20)
                self.assertEqual(p.returncode, 0, (stmt, p.stdout, p.stderr))
                self.assertIn("top.y", _paths_by_ep(d), stmt)
                self.assertGreaterEqual(_paths_by_ep(d)["top.y"]["comb_fo4"], 4.8, stmt)

            sv_sx = _write_file(
                os.path.join(td, "k38_shift_xor.sv"),
                "module top(input logic [31:0] a, b, input logic [7:0] d,\n"
                "           output logic [31:0] c, output logic [7:0] y_gf, output logic [15:0] y_crc16);\n"
                "  logic [31:0] m; assign m = a * b;\n"
                "  always_comb begin\n"
                "    c = m;\n"
                "    for (int i = 0; i < 16; i++) c = (c >> 1) ^ (c[0] ? 32'hEDB88320 : 32'h0);\n"
                "  end\n"
                "  always_comb begin\n"
                "    y_gf = m[7:0];\n"
                "    for (int i = 0; i < 8; i++) y_gf = {y_gf[6:0], 1'b0} ^ (y_gf[7] ? 8'h1b : 8'h00);\n"
                "  end\n"
                "  always_comb begin\n"
                "    y_crc16 = m[15:0];\n"
                "    for (int i = 0; i < 8; i++) y_crc16 = {y_crc16[14:0], 1'b0} ^ ((y_crc16[15] ^ d[i]) ? 16'h1021 : 16'h0);\n"
                "  end\n"
                "endmodule\n",
            )
            psx, dsx, _ = _run_lde_json([sv_sx], "top", timeout_s=20)
            self.assertEqual(psx.returncode, 0, (psx.stdout, psx.stderr))
            ep = _paths_by_ep(dsx)
            self.assertAlmostEqual(ep["top.c"]["comb_fo4"], 28.0, places=2)
            self.assertAlmostEqual(ep["top.y_gf"]["comb_fo4"], 26.4, places=2)
            self.assertAlmostEqual(ep["top.y_crc16"]["comb_fo4"], 26.4, places=2)

            sv_mw_cancel = _write_file(
                os.path.join(td, "k38_mw_cancel.sv"),
                "module top(input logic [31:0] a, b, input logic [3:0] d, input logic k, output logic [31:0] y);\n"
                "  logic [31:0] m, t; assign m = a * b;\n"
                "  always_comb begin\n"
                "    y = '0;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      t = m ^ {31'd0, d[i]};\n"
                "      y = y ^ t ^ {31'd0, k} ^ {31'd0, k};\n"
                "    end\n"
                "  end\n"
                "endmodule\n",
            )
            pmw, dmw, _ = _run_lde_json([sv_mw_cancel], "top", timeout_s=20)
            self.assertEqual(pmw.returncode, 0, (pmw.stdout, pmw.stderr))
            ep_mw = _paths_by_ep(dmw)
            last_op = str(((ep_mw["top.y"].get("stages") or [{}])[-1]).get("operator", ""))
            self.assertNotIn("GF2-Xor", last_op)
            self.assertIn("Tree Xor", last_op)
            self.assertAlmostEqual(ep_mw["top.y"]["comb_fo4"], 28.0, places=2)

    def test_06_keep39_inv_zero_and_keep40_carried_dep_add_and_determinism(self):
        with tempfile.TemporaryDirectory(prefix="lde_r12_k39_40_") as td:
            sv_k39 = _write_file(
                os.path.join(td, "k39_inv_zero.sv"),
                "module top(input logic [31:0] a, b, d,\n"
                "           output logic [31:0] y, yc, y0, y1, y2, y_zero);\n"
                "  logic [31:0] m; assign m = a * b;\n"
                "  logic [31:0] zmask; assign zmask = '0;\n"
                "  logic z; assign z = 1'b0;\n"
                "  assign y = (m & ~zmask) + d;\n"
                "  assign yc = m + d;\n"
                "  assign y0 = {31'd0, m[0] & ~z};\n"
                "  assign y1 = {31'd0, m[0] & !z};\n"
                "  assign y2 = {31'd0, m[0] & (~z)};\n"
                "  assign y_zero = m & zmask;\n"
                "endmodule\n",
            )
            p39, d39, _ = _run_lde_json([sv_k39], "top", timeout_s=20)
            self.assertEqual(p39.returncode, 0, (p39.stdout, p39.stderr))
            ep39 = _paths_by_ep(d39)
            self.assertAlmostEqual(ep39["top.y"]["comb_fo4"], 31.0, places=2)
            self.assertAlmostEqual(ep39["top.yc"]["comb_fo4"], 30.0, places=2)
            self.assertAlmostEqual(ep39["top.y0"]["comb_fo4"], 21.0, places=2)
            self.assertAlmostEqual(ep39["top.y1"]["comb_fo4"], 21.0, places=2)
            self.assertAlmostEqual(ep39["top.y2"]["comb_fo4"], 21.0, places=2)
            self.assertNotIn("top.y_zero", ep39)

            sv_k40 = _write_file(
                os.path.join(td, "k40_carried_add.sv"),
                "module top(input logic [31:0] a, b, d, input logic [7:0] v,\n"
                "           output logic [31:0] y, y_rip, output logic c, output logic [3:0] p);\n"
                "  logic [31:0] m; assign m = a * b;\n"
                "  logic [8:0] acc;\n"
                "  logic [15:0] sm;\n"
                "  always_comb begin\n"
                "    acc = '0;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      acc = acc + m[8*i+:8];\n"
                "      acc = {1'b0, acc[7:0]} + acc[8];\n"
                "    end\n"
                "  end\n"
                "  assign y = {24'd0, ~acc[7:0]};\n"
                "  always_comb begin\n"
                "    c = 1'b0;\n"
                "    sm = '0;\n"
                "    for (int i = 0; i < 16; i++) {c, sm[i]} = m[i] + d[i] + c;\n"
                "  end\n"
                "  assign y_rip = {16'd0, sm};\n"
                "  always_comb begin\n"
                "    p = '0;\n"
                "    for (int i = 0; i < 8; i++) p = p + v[i];\n"
                "  end\n"
                "endmodule\n",
            )
            p40, d40, _ = _run_lde_json([sv_k40], "top", timeout_s=20)
            self.assertEqual(p40.returncode, 0, (p40.stdout, p40.stderr))
            ep40 = _paths_by_ep(d40)
            self.assertAlmostEqual(ep40["top.y"]["comb_fo4"], 44.5, places=2)
            self.assertAlmostEqual(ep40["top.c"]["comb_fo4"], 46.0, places=2)
            self.assertGreaterEqual(ep40["top.y_rip"]["comb_fo4"], 48.0)
            p_ops = " ".join(str(s.get("operator", "")) for s in ep40["top.p"].get("stages") or [])
            self.assertIn("Popcount CSA", p_ops)

            # Determinism & cross-flag agreement on representative Round 12 design.
            pw1, dw1, _ = _run_lde_json([sv_k40], "top", extra_args=["--workers", "1"], env_extra={"PYTHONHASHSEED": "0"}, timeout_s=20)
            pw2, dw2, _ = _run_lde_json([sv_k40], "top", extra_args=["--workers", "2"], env_extra={"PYTHONHASHSEED": "1"}, timeout_s=20)
            po0, do0, _ = _run_lde_json([sv_k40], "top", env_extra={"LDE_O1_MEMO": "0"}, timeout_s=20)
            po1, do1, _ = _run_lde_json([sv_k40], "top", env_extra={"LDE_O1_MEMO": "1"}, timeout_s=20)
            pag, dag, _ = _run_lde_json([sv_k40], "top", env_extra={"LDE_W27_AGREE": "1", "LDE_M3_SHADOW": "1"}, timeout_s=20)
            cpath = os.path.join(td, "k40.cache")
            pc1, dc1, _ = _run_lde_json([sv_k40], "top", extra_args=["--cache", cpath], timeout_s=20)
            pc2, dc2, _ = _run_lde_json([sv_k40], "top", extra_args=["--cache", cpath], timeout_s=20)
            for proc in (pw1, pw2, po0, po1, pag, pc1, pc2):
                self.assertEqual(proc.returncode, 0, (proc.stdout, proc.stderr))
            base = _canonical_paths(dw1)
            self.assertEqual(base, _canonical_paths(dw2))
            self.assertEqual(base, _canonical_paths(do0))
            self.assertEqual(base, _canonical_paths(do1))
            self.assertEqual(base, _canonical_paths(dag))
            self.assertEqual(base, _canonical_paths(dc1))
            self.assertEqual(base, _canonical_paths(dc2))


if __name__ == "__main__":
    unittest.main()
