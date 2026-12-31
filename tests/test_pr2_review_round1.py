#!/usr/bin/env python3
"""PR #2 Round 1 review regression suite (KEEP-1 through KEEP-15, NOTE-1, NOTE-2)."""

import json
import os
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
TESTS = os.path.dirname(os.path.abspath(__file__))

for _p in (SRC, TESTS):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import eval_harness
import sta_align
import sta_parser
import ux_cli


def _run_lde(args, extra_env=None):
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    if extra_env:
        env.update(extra_env)
    cmd = [sys.executable, "-B", os.path.join(SRC, "lde.py")] + list(args)
    return subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True)


def _run_lde_json(sv_files, top, extra_args=(), terminal_only=False):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r1_") as td:
        out_j = os.path.join(td, "out.json")
        cmd = ["--top", top, "--no-report", "--format", "json", "-o", out_j]
        if terminal_only:
            cmd.append("--terminal-only")
        cmd.extend(extra_args)
        cmd.extend(sv_files)
        proc = _run_lde(cmd)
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


def _deep_chain_620_sv(z_op="&"):
    return (
        "module top(input logic clk, input logic [622:0] a, output logic q0,q1,q2,q3,z);\n"
        "  logic [622:0] s;\n"
        "  assign s[0] = a[0];\n"
        "  for (genvar i=1;i<=620;i+=2) begin : g\n"
        "    assign s[i] = s[i-1] ^ a[i];\n"
        "    assign s[i+1] = s[i] & a[i+1];\n"
        "  end\n"
        "  always_ff @(posedge clk) begin\n"
        f"    q0 <= s[100]; q1 <= s[200]; q2 <= s[300]; q3 <= s[400]; z <= a[0] {z_op} a[1];\n"
        "  end\n"
        "endmodule\n"
    )


def _sub_keep11_sv():
    return (
        "module leaf(input logic clk, input logic [7:0] a, b, output logic [7:0] o);\n"
        "  logic [7:0] cnt;\n"
        "  always_ff @(posedge clk) cnt <= a * b;\n"
        "  assign o = cnt;\n"
        "endmodule\n"
        "module top(input logic clk, input logic [7:0] a, b, output logic [7:0] y);\n"
        "  logic [7:0] cnt;\n"
        "  logic [3:0] flags;\n"
        "  always_ff @(posedge clk) begin\n"
        "    cnt <= a;\n"
        "    flags[0] <= (a + b) > 8'd9;\n"
        "    flags[3:1] <= b[3:1];\n"
        "  end\n"
        "  leaf u_a(.clk, .a(cnt), .b(b), .o(y));\n"
        "endmodule\n"
    )


class PR2ReviewRound1Test(unittest.TestCase):
    def test_01_keep1_and_note1_runtime_int_and_sticky_inc(self):
        with tempfile.TemporaryDirectory(prefix="lde_k1_") as td:
            # Runtime int assignment before for-loop using i++ vs i=i+1.
            sv_inc = _write_file(
                os.path.join(td, "inc.sv"),
                "module top(input logic [31:0] a,b,c, output logic [31:0] y);\n"
                "  always_comb begin\n"
                "    int tmp;\n"
                "    tmp = a * b;\n"
                "    y = '0;\n"
                "    for (int i=0;i<8;i++) y[i] = tmp[i] ^ c[i];\n"
                "  end\n"
                "endmodule\n",
            )
            sv_add = _write_file(
                os.path.join(td, "add.sv"),
                "module top(input logic [31:0] a,b,c, output logic [31:0] y);\n"
                "  always_comb begin\n"
                "    int tmp;\n"
                "    tmp = a * b;\n"
                "    y = '0;\n"
                "    for (int i=0;i<8;i=i+1) y[i] = tmp[i] ^ c[i];\n"
                "  end\n"
                "endmodule\n",
            )
            p1, d1 = _run_lde_json([sv_inc], "top")
            p2, d2 = _run_lde_json([sv_add], "top")
            self.assertEqual(p1.returncode, 0, p1.stderr)
            self.assertEqual(p2.returncode, 0, p2.stderr)
            m1, m2 = _paths_by_ep(d1), _paths_by_ep(d2)
            self.assertIn("top.y[0]", m1)
            self.assertAlmostEqual(m1["top.y[0]"]["comb_fo4"], 21.6, places=2)
            self.assertEqual(m1["top.y[0]"]["comb_fo4"], m2["top.y[0]"]["comb_fo4"])

            # Popcount compound-assign form with i++ vs i=i+1.
            pop_tpl = (
                "module top(input logic [15:0] v, output logic [4:0] y);\n"
                "  always_comb begin\n"
                "    int cnt;\n"
                "    cnt = 0;\n"
                "    for (int i=0;i<16;{step}) cnt += v[i];\n"
                "    y = cnt;\n"
                "  end\n"
                "endmodule\n"
            )
            pp1, dp1 = _run_lde_json([_write_file(os.path.join(td, "p1.sv"), pop_tpl.format(step="i++"))], "top")
            pp2, dp2 = _run_lde_json([_write_file(os.path.join(td, "p2.sv"), pop_tpl.format(step="i=i+1"))], "top")
            self.assertEqual(pp1.returncode, 0, pp1.stderr)
            self.assertEqual(pp2.returncode, 0, pp2.stderr)
            mp1, mp2 = _paths_by_ep(dp1), _paths_by_ep(dp2)
            self.assertIn("top.y", mp1)
            self.assertGreater(mp1["top.y"]["comb_fo4"], 0.0)
            self.assertEqual(mp1["top.y"]["comb_fo4"], mp2["top.y"]["comb_fo4"])

            # NOTE-1: sticky-first-hit loop with i++ matches i=i+1 (no LOOPBRK over-estimate).
            stk_tpl = (
                "module top(input logic [7:0] req, output logic [2:0] idx, output logic hit);\n"
                "  always_comb begin\n"
                "    hit = 1'b0;\n"
                "    idx = 3'd0;\n"
                "    for (int i=0;i<8;{step}) begin\n"
                "      if (!hit && req[i]) begin\n"
                "        hit = 1'b1;\n"
                "        idx = i[2:0];\n"
                "      end\n"
                "    end\n"
                "  end\n"
                "endmodule\n"
            )
            ps1, ds1 = _run_lde_json([_write_file(os.path.join(td, "s1.sv"), stk_tpl.format(step="i++"))], "top")
            ps2, ds2 = _run_lde_json([_write_file(os.path.join(td, "s2.sv"), stk_tpl.format(step="i=i+1"))], "top")
            self.assertEqual(ps1.returncode, 0, ps1.stderr)
            self.assertEqual(ps2.returncode, 0, ps2.stderr)
            self.assertIn("loop-cut stage creations (walk): 0", ps1.stdout + ps1.stderr)
            for _row in ds1.get("paths") or []:
                for _st in _row.get("stages") or []:
                    self.assertNotIn("LoopBreak", _st.get("operator", ""))
            ms1, ms2 = _paths_by_ep(ds1), _paths_by_ep(ds2)
            self.assertEqual(ms1["top.idx"]["comb_fo4"], ms2["top.idx"]["comb_fo4"])
            self.assertLess(ms1["top.idx"]["comb_fo4"], 12.0)

    def test_02_keep2_const_zero_with_element_and_struct_override(self):
        with tempfile.TemporaryDirectory(prefix="lde_k2_") as td:
            # Include an unrelated array so _ARRAY_BASE_INDEX is non-empty,
            # exercising the _DOT_CHILD_BASES index directly.
            sv = _write_file(
                os.path.join(td, "k2.sv"),
                "module top(\n"
                "  input logic [31:0] p, q, r_in, x, input logic a,\n"
                "  input logic [7:0] u_in,\n"
                "  output logic [31:0] y, y2, output logic [7:0] u_out\n"
                ");\n"
                "  typedef struct packed { logic [15:0] hi; logic [15:0] lo; } s_t;\n"
                "  logic [7:0] arr [2];\n"
                "  assign arr[0] = u_in;\n"
                "  assign arr[1] = ~u_in;\n"
                "  assign u_out = arr[a];\n"
                "  logic [31:0] t, deep;\n"
                "  always_comb begin t = '0; t[3] = a; end\n"
                "  assign deep = (p + q) * r_in;\n"
                "  assign y = deep & t;\n"
                "  s_t rs;\n"
                "  always_comb begin rs = '0; rs.lo = p[15:0]; end\n"
                "  assign y2 = (x * x) & rs;\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertIn("top.y", eps)
            self.assertGreaterEqual(eps["top.y"]["comb_fo4"], 25.0)
            self.assertIn("top.y2", eps)
            self.assertGreaterEqual(eps["top.y2"]["comb_fo4"], 20.0)

            # Indexed array element overridden via struct member and 2D element (plus generate child).
            sv_idx = _write_file(
                os.path.join(td, "k2_idx.sv"),
                "module child(input logic [31:0] p, q, r_in, input logic a, output logic [31:0] y1, y2);\n"
                "  typedef struct packed { logic [15:0] hi; logic [15:0] lo; } s_t;\n"
                "  s_t arr [2];\n"
                "  logic [31:0] arr2 [2];\n"
                "  logic [31:0] deep;\n"
                "  assign deep = (p + q) * r_in;\n"
                "  always_comb begin\n"
                "    arr[0] = '0; arr[0].lo = p[15:0]; arr[1] = '0;\n"
                "    arr2[0] = '0; arr2[0][3] = a; arr2[1] = '0;\n"
                "  end\n"
                "  assign y1 = deep & arr[0];\n"
                "  assign y2 = deep & arr2[0];\n"
                "endmodule\n"
                "module top(input logic [31:0] p, q, r_in, input logic a,\n"
                "           output logic [31:0] y1, y1_or, y2, y3, y_zero, yc1, yc2);\n"
                "  typedef struct packed { logic [15:0] hi; logic [15:0] lo; } s_t;\n"
                "  s_t arr [2];\n"
                "  logic [31:0] arr2 [2];\n"
                "  logic [31:0] deep;\n"
                "  assign deep = (p + q) * r_in;\n"
                "  always_comb begin\n"
                "    arr[0] = '0; arr[0].lo = p[15:0]; arr[1] = '0;\n"
                "    arr2[0] = '0; arr2[0][3] = a; arr2[1] = '0;\n"
                "  end\n"
                "  assign y1 = deep & arr[0];\n"
                "  assign y1_or = deep | arr[0];\n"
                "  assign y2 = deep & arr2[0];\n"
                "  assign y3 = deep | arr2[0];\n"
                "  assign y_zero = deep & arr[1];\n"
                "  child u_c(.p(p), .q(q), .r_in(r_in), .a(a), .y1(yc1), .y2(yc2));\n"
                "endmodule\n",
            )
            pi, di = _run_lde_json([sv_idx], "top")
            self.assertEqual(pi.returncode, 0, pi.stderr)
            epsi = _paths_by_ep(di)
            for ep in ("top.y1", "top.y2", "top.yc1", "top.yc2"):
                self.assertIn(ep, epsi, f"{ep} falsely folded to 0")
                self.assertGreaterEqual(epsi[ep]["comb_fo4"], 25.0, f"{ep}: {epsi[ep]}")
            for ep in ("top.y1_or", "top.y3"):
                self.assertIn(ep, epsi)
                self.assertGreaterEqual(epsi[ep]["comb_fo4"], 31.0, f"{ep}: {epsi[ep]}")
            self.assertNotIn("top.y_zero", epsi, "unmodified arr[1] == '0 should still fold")

    def test_03_keep3_1b_signed_sra_unsigned_context(self):
        with tempfile.TemporaryDirectory(prefix="lde_k3_") as td:
            sv = _write_file(
                os.path.join(td, "k3.sv"),
                "module top(\n"
                "  input logic signed as_i, input logic [15:0] p, q, input logic [31:0] u,\n"
                "  output logic [31:0] y, output logic signed ys\n"
                ");\n"
                "  logic [31:0] s;\n"
                "  assign s = p * q;\n"
                "  assign y = (as_i >>> s) + u;\n"
                "  assign ys = as_i >>> s;\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertIn("top.y", eps)
            self.assertGreater(eps["top.y"]["comb_fo4"], 20.0)
            # Pure signed 1-bit >>> control stays a zero-delay wire.
            self.assertNotIn("top.ys", eps)

    def test_04_keep4_size_cast_typed_localparam_and_matches(self):
        with tempfile.TemporaryDirectory(prefix="lde_k4_") as td:
            cases = {
                "cast_for": (
                    "module top(input logic [31:0] a, b, output logic [31:0] y);\n"
                    "  always_comb begin\n"
                    "    y = a;\n"
                    "    for (int i=4;i<6;i++) if (2'(i) == 2'd0) y = a * b;\n"
                    "  end\n"
                    "endmodule\n"
                ),
                "cast_gen": (
                    "module top(input logic [7:0] a, b, output logic [15:0] y);\n"
                    "  for (genvar i=4;i<6;i++) begin : g\n"
                    "    if (2'(i) == 2'd0) assign y = a * b;\n"
                    "    else assign y = {8'd0, a};\n"
                    "  end\n"
                    "endmodule\n"
                ),
                "typed_lp": (
                    "module top(input logic [7:0] a, b, output logic [15:0] y);\n"
                    "  for (genvar i=4;i<5;i++) begin : g\n"
                    "    localparam logic [1:0] K = i;\n"
                    "    if (K == 0) assign y = a * b;\n"
                    "    else assign y = {8'd0, a};\n"
                    "  end\n"
                    "endmodule\n"
                ),
                "impl_lp": (
                    "module top(input logic [7:0] a, b, output logic [15:0] y);\n"
                    "  for (genvar i=4;i<5;i++) begin : g\n"
                    "    localparam [1:0] K2 = i;\n"
                    "    if (K2 == 0) assign y = a * b;\n"
                    "    else assign y = {8'd0, a};\n"
                    "  end\n"
                    "endmodule\n"
                ),
                "matches_if": (
                    "module top(input logic [31:0] a, b, output logic [31:0] y);\n"
                    "  localparam logic [7:0] P = 8'd0;\n"
                    "  always_comb begin\n"
                    "    y = 32'd0;\n"
                    "    if (P matches 8'd0) y = a * b;\n"
                    "  end\n"
                    "endmodule\n"
                ),
            }
            for name, body in cases.items():
                sp = _write_file(os.path.join(td, f"{name}.sv"), body)
                proc, data = _run_lde_json([sp], "top")
                self.assertEqual(proc.returncode, 0, f"{name}: {proc.stderr}")
                eps = _paths_by_ep(data)
                self.assertIn("top.y", eps, f"{name}: top.y missing")
                self.assertGreaterEqual(eps["top.y"]["comb_fo4"], 10.0, f"{name}: {eps['top.y']}")

    def test_05_keep5_mutual_exclusion_width_signed_reassignment(self):
        with tempfile.TemporaryDirectory(prefix="lde_k5_") as td:
            sv = _write_file(
                os.path.join(td, "k5.sv"),
                "module top(\n"
                "  input logic [3:0] a, b, input logic signed [3:0] x, input logic [1:0] sel,\n"
                "  input logic [7:0] d0, d1, d2, d3, d4,\n"
                "  output logic [7:0] y_w, y_s, y_r, y_loop, y_ok\n"
                ");\n"
                "  assign y_w = ((a+b)==4'd0) ? d0 : ((a+b)==5'd16) ? d1 : ((a+b)==5'd17) ? d2 : ((a+b)==5'd18) ? d3 : d4;\n"
                "  assign y_s = (x < 3) ? d0 : (x > 4'd13) ? d1 : (x == 4'd4) ? d2 : (x == 4'd5) ? d3 : d4;\n"
                "  logic [3:0] s;\n"
                "  always_comb begin\n"
                "    y_r = d0;\n"
                "    s = a; if (s==4'd0) y_r = d1;\n"
                "    s = b; if (s==4'd1) y_r = d2;\n"
                "    s = a^b; if (s==4'd2) y_r = d3;\n"
                "    s = a&b; if (s==4'd3) y_r = d4;\n"
                "  end\n"
                "  logic [3:0] sl;\n"
                "  always_comb begin\n"
                "    y_loop = d0;\n"
                "    for (int i=0;i<4;i++) begin\n"
                "      sl = a + i[3:0];\n"
                "      if (sl == i[3:0]) y_loop = d1;\n"
                "    end\n"
                "  end\n"
                "  assign y_ok = (sel == 2'd0) ? d0 : (sel == 2'd1) ? d1 : (sel == 2'd2) ? d2 : d3;\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            for ep in ("top.y_w", "top.y_s", "top.y_r"):
                ops = [st.get("operator", "") for st in eps[ep]["stages"]]
                self.assertFalse(any("(decoded)" in op for op in ops), f"{ep} wrongly decoded: {ops}")
                self.assertTrue(any("priority" in op for op in ops), f"{ep} missing priority: {ops}")
            self.assertIn("top.y_loop", eps)
            loop_ops = [st.get("operator", "") for st in eps["top.y_loop"]["stages"]]
            self.assertFalse(any("(decoded)" in op for op in loop_ops), f"y_loop wrongly decoded: {loop_ops}")
            ok_ops = [st.get("operator", "") for st in eps["top.y_ok"]["stages"]]
            self.assertTrue(any("(decoded)" in op for op in ok_ops), f"y_ok should decode: {ok_ops}")

    def test_06_keep6_and_note2_tier3_tainted_depth_chain(self):
        with tempfile.TemporaryDirectory(prefix="lde_k6_") as td:
            sv = _write_file(os.path.join(td, "f.sv"), _deep_chain_620_sv("&"))
            cache_p = os.path.join(td, "c.ldec")
            p_seed, d_seed = _run_lde_json([sv], "top", extra_args=["--cache", cache_p], terminal_only=True)
            self.assertEqual(p_seed.returncode, 0, p_seed.stderr)
            self.assertFalse(os.path.exists(cache_p), "Tainted run must not persist cache")
            m_seed = _paths_by_ep(d_seed)
            self.assertAlmostEqual(m_seed["top.q3_dpin"]["total_fo4"], 521.5, places=2)
            self.assertAlmostEqual(m_seed["top.q2_dpin"]["total_fo4"], 391.5, places=2)

            _write_file(sv, _deep_chain_620_sv("^"))
            p_inc, d_inc = _run_lde_json([sv], "top", extra_args=["--cache", cache_p], terminal_only=True)
            p_cold, d_cold = _run_lde_json([sv], "top", extra_args=["--no-cache"], terminal_only=True)
            self.assertEqual(p_inc.returncode, 0, p_inc.stderr)
            self.assertEqual(p_cold.returncode, 0, p_cold.stderr)
            self.assertEqual(d_inc["paths"], d_cold["paths"])
            m_inc = _paths_by_ep(d_inc)
            self.assertAlmostEqual(m_inc["top.q3_dpin"]["total_fo4"], 521.5, places=2)
            self.assertAlmostEqual(m_inc["top.q2_dpin"]["total_fo4"], 391.5, places=2)
            self.assertFalse(os.path.exists(cache_p), "Tainted edit run must not persist cache")

    def test_07_keep7_workers_1_eq_2_on_deep_chain(self):
        with tempfile.TemporaryDirectory(prefix="lde_k7_") as td:
            sv = _write_file(os.path.join(td, "f.sv"), _deep_chain_620_sv("&"))
            j1 = os.path.join(td, "w1.json")
            j2 = os.path.join(td, "w2.json")
            p1 = _run_lde(["--top", "top", "--terminal-only", "--no-report", "--workers", "1", "--format", "json", "-o", j1, sv])
            p2 = _run_lde(["--top", "top", "--terminal-only", "--no-report", "--workers", "2", "--format", "json", "-o", j2, sv])
            self.assertEqual(p1.returncode, 0, p1.stderr)
            self.assertEqual(p2.returncode, 0, p2.stderr)
            with open(j1, "rb") as f1, open(j2, "rb") as f2:
                b1, b2 = f1.read(), f2.read()
            self.assertEqual(b1, b2)
            m2 = _paths_by_ep(json.loads(b2.decode("utf-8")))
            self.assertAlmostEqual(m2["top.q3_dpin"]["total_fo4"], 521.5, places=2)
            self.assertAlmostEqual(m2["top.q2_dpin"]["total_fo4"], 391.5, places=2)

    def test_08_keep8_mid_run_source_edit_skips_cache_write(self):
        with tempfile.TemporaryDirectory(prefix="lde_k8_") as td:
            def _make_sv(expr):
                return (
                    "module leaf(input logic [15:0] a, b, output logic [31:0] y);\n"
                    f"  assign y = {expr};\n"
                    "endmodule\n"
                    "module top(input logic clk, input logic [15:0] a, b, output logic [31:0] q);\n"
                    "  logic [31:0] acc [60];\n"
                    "  for (genvar i=0;i<60;i++) begin : g\n"
                    "    leaf u_l(.a(a + i[15:0]), .b(b ^ i[15:0]), .y(acc[i]));\n"
                    "  end\n"
                    "  logic [31:0] s;\n"
                    "  always_comb begin\n"
                    "    s = 32'd0;\n"
                    "    for (int i=0;i<60;i++) s = s ^ acc[i];\n"
                    "  end\n"
                    "  always_ff @(posedge clk) q <= s;\n"
                    "endmodule\n"
                )
            v1 = _make_sv("a & b")
            v2 = _make_sv("a * b + (a ^ b) * a")
            d_sv = _write_file(os.path.join(td, "d.sv"), v1)
            cache_p = os.path.join(td, "c.ldec")
            j_during = os.path.join(td, "during.json")
            log_p = os.path.join(td, "during.log")
            env = os.environ.copy()
            env["PYTHONDONTWRITEBYTECODE"] = "1"
            cmd = [
                sys.executable, "-B", os.path.join(SRC, "lde.py"),
                "--top", "top", "--no-report", "--max-paths", "999",
                "--cache", cache_p, "--format", "json", "-o", j_during, d_sv,
            ]
            with open(log_p, "w", encoding="utf-8") as lfh:
                proc = subprocess.Popen(cmd, cwd=ROOT, env=env, stdout=lfh, stderr=subprocess.STDOUT)
                t0 = time.monotonic()
                swapped = False
                while proc.poll() is None and (time.monotonic() - t0) < 30.0:
                    if not swapped and os.path.isfile(log_p):
                        with open(log_p, "r", encoding="utf-8") as rf:
                            if "Parse + Elaborate" in rf.read():
                                _write_file(d_sv, v2)
                                swapped = True
                    time.sleep(0.01)
                proc.wait(timeout=60)
            self.assertEqual(proc.returncode, 0)
            if not swapped:
                _write_file(d_sv, v2)
            p_warm, d_warm = _run_lde_json([d_sv], "top", extra_args=["--max-paths", "999", "--cache", cache_p])
            p_cold, d_cold = _run_lde_json([d_sv], "top", extra_args=["--max-paths", "999", "--no-cache"])
            self.assertEqual(p_warm.returncode, 0, p_warm.stderr)
            self.assertEqual(p_cold.returncode, 0, p_cold.stderr)
            self.assertEqual(
                _paths_by_ep(d_warm)["top.q_dpin"]["total_fo4"],
                _paths_by_ep(d_cold)["top.q_dpin"]["total_fo4"],
            )
            self.assertGreater(_paths_by_ep(d_warm)["top.q_dpin"]["total_fo4"], 20.0)

    def test_09_keep9_glob_source_bypasses_cache(self):
        with tempfile.TemporaryDirectory(prefix="lde_k9_") as td:
            rtl_dir = os.path.join(td, "rtl")
            _write_file(
                os.path.join(rtl_dir, "m.sv"),
                "`ifndef OP\n"
                "`define OP &\n"
                "`endif\n"
                "module top(input logic clk, input logic [15:0] a, b, output logic [15:0] q);\n"
                "  always_ff @(posedge clk) q <= a `OP b;\n"
                "endmodule\n",
            )
            glob_arg = os.path.join(rtl_dir, "*.sv")
            cache_p = os.path.join(td, "g.ldec")
            p1, d1 = _run_lde_json([glob_arg], "top", extra_args=["--cache", cache_p])
            self.assertEqual(p1.returncode, 0, p1.stderr)
            self.assertAlmostEqual(_paths_by_ep(d1)["top.q_dpin"]["total_fo4"], 2.5, places=2)
            self.assertFalse(os.path.exists(cache_p), "Glob source must bypass cache write")

            _write_file(os.path.join(rtl_dir, "a.sv"), "`define OP *\n")
            p2, d2 = _run_lde_json([glob_arg], "top", extra_args=["--cache", cache_p])
            p3, d3 = _run_lde_json([glob_arg], "top", extra_args=["--no-cache"])
            self.assertEqual(p2.returncode, 0, p2.stderr)
            self.assertEqual(p3.returncode, 0, p3.stderr)
            self.assertEqual(
                _paths_by_ep(d2)["top.q_dpin"]["total_fo4"],
                _paths_by_ep(d3)["top.q_dpin"]["total_fo4"],
            )
            self.assertGreater(_paths_by_ep(d2)["top.q_dpin"]["total_fo4"], 10.0)

    def test_10_keep10_t2_ratchet_rejects_scale_and_single_zero(self):
        base_data = eval_harness._run_lde_on_calib(eval_harness.DEFAULT_TRUTH_DIR)
        v_base = eval_harness.run_t2_gates(
            eval_harness.DEFAULT_TRUTH_DIR, lde_override_fn=lambda _d: base_data
        )
        self.assertTrue(v_base["passed"], v_base["failures"])

        for mult in (5.0, 10.0):
            scaled = eval_harness._mutate_comb_by_stem(base_data, lambda _d, _s, c, _m=mult: c * _m)
            vs = eval_harness.run_t2_gates(
                eval_harness.DEFAULT_TRUTH_DIR, lde_override_fn=lambda _d, _sc=scaled: _sc
            )
            self.assertFalse(vs["passed"], f"all x{mult} unexpectedly passed")

        mut = eval_harness.run_mutation_sanity(eval_harness.DEFAULT_TRUTH_DIR)
        self.assertTrue(mut["passed"], mut["mutations"])
        self.assertTrue(mut["mutations"]["scale_x5"]["rejected"])
        self.assertTrue(mut["mutations"]["zero_12_endpoints"]["rejected"])
        single = mut["mutations"]["zero_every_single_nonzero_endpoint"]
        self.assertTrue(single["rejected"], single)
        self.assertGreaterEqual(single["checked"], 30)

    def test_11_keep11_fail_closed_alignment_prefix_and_indices(self):
        with tempfile.TemporaryDirectory(prefix="lde_k11_") as td:
            sv = _write_file(os.path.join(td, "sub.sv"), _sub_keep11_sv())
            p, data = _run_lde_json([sv], "top", terminal_only=True)
            self.assertEqual(p.returncode, 0, p.stderr)
            eps = [row["endpoint"] for row in data["paths"]]
            trie = sta_align.EndpointPrefixTree(eps)
            #flags_reg[2] must not align to top.flags[0]_dpin
            self.assertEqual(trie.align_endpoint("flags_reg[2]")["status"], "unmatched")
            # u_a/cnt_reg[7] aligns uniquely to top.u_a.cnt_dpin
            self.assertEqual(trie.align_endpoint("u_a/cnt_reg[7]")["lde_endpoint"], "top.u_a.cnt_dpin")
            # cnt_reg[0] must never align to top.u_a.cnt_dpin
            cnt_res = trie.align_endpoint("cnt_reg[0]")
            self.assertNotEqual(cnt_res.get("lde_endpoint"), "top.u_a.cnt_dpin")
            # Without top.cnt_dpin in candidates, cnt_reg[0] must fail closed as unmatched.
            trie_no_top_cnt = sta_align.EndpointPrefixTree([e for e in eps if e != "top.cnt_dpin"])
            self.assertEqual(trie_no_top_cnt.align_endpoint("cnt_reg[0]")["status"], "unmatched")

    def test_12_keep12_explain_sta_report_full_trie_worst_slack(self):
        with tempfile.TemporaryDirectory(prefix="lde_k12_") as td:
            sv = _write_file(os.path.join(td, "sub.sv"), _sub_keep11_sv())
            lde_j = os.path.join(td, "lde.json")
            p = _run_lde(["--top", "top", "--terminal-only", "--no-report", "--format", "json", "-o", lde_j, sv])
            self.assertEqual(p.returncode, 0, p.stderr)
            rpt = _write_file(
                os.path.join(td, "r.rpt"),
                "Startpoint: a\nEndpoint: cnt_reg[0]\nPath Group: reg2reg\nPath Type: max\n"
                "Point Incr Path\n"
                "a (in) 0.00 0.00 r\n"
                "u1/Z (BUF_X1) 0.02 0.02 r\n"
                "cnt_reg[0]/D (DFF_X1) 0.00 0.02 r\n"
                "data arrival time 0.02\n"
                "slack (MET) 0.90\n\n"
                "Startpoint: a\nEndpoint: u_a/cnt_reg[7]\nPath Group: reg2reg\nPath Type: max\n"
                "Point Incr Path\n"
                "a (in) 0.00 0.00 r\n"
                "m1/Z (AND2_X1) 1.40 1.40 r\n"
                "u_a/cnt_reg[7]/D (DFF_X1) 0.00 1.40 r\n"
                "data arrival time 1.40\n"
                "slack (VIOLATED) -0.55\n",
            )
            pe = _run_lde(["explain", "--lde-json", lde_j, "--endpoint", "top.u_a.cnt_dpin", "--sta-report", rpt])
            self.assertEqual(pe.returncode, 0, pe.stderr)
            self.assertIn("slack=-0.55ns", pe.stdout)

            # Independent bit-level test: top.q[0]_dpin (+0.90) vs top.q[1]_dpin (-0.70).
            j_bits = _write_file(
                os.path.join(td, "bits.json"),
                json.dumps({
                    "schema_version": 1,
                    "metadata": {"total_paths": 2, "top_module": "top"},
                    "paths": [
                        {"endpoint": "top.q[0]_dpin", "total_fo4": 5.0, "comb_fo4": 3.5, "ff_overhead": 1.5, "stages": []},
                        {"endpoint": "top.q[1]_dpin", "total_fo4": 9.0, "comb_fo4": 7.5, "ff_overhead": 1.5, "stages": []},
                    ],
                }),
            )
            rpt_bits = _write_file(
                os.path.join(td, "bits.rpt"),
                "Startpoint: a\nEndpoint: q_reg[0]\nPath Group: reg2reg\nPath Type: max\n"
                "Point Incr Path\n"
                "a (in) 0.00 0.00 r\n"
                "g0/Z (AND2_X1) 0.10 0.10 r\n"
                "q_reg[0]/D (DFF_X1) 0.00 0.10 r\n"
                "data arrival time 0.10\n"
                "slack (MET) 0.90\n\n"
                "Startpoint: a\nEndpoint: q_reg[1]\nPath Group: reg2reg\nPath Type: max\n"
                "Point Incr Path\n"
                "a (in) 0.00 0.00 r\n"
                "g1/Z (AND2_X1) 1.70 1.70 r\n"
                "q_reg[1]/D (DFF_X1) 0.00 1.70 r\n"
                "data arrival time 1.70\n"
                "slack (VIOLATED) -0.70\n",
            )
            pb = _run_lde(["explain", "--lde-json", j_bits, "--endpoint", "top.q[1]_dpin", "--sta-report", rpt_bits])
            self.assertEqual(pb.returncode, 0, pb.stderr)
            self.assertIn("slack=-0.7ns", pb.stdout)
            self.assertNotIn("slack=0.9ns", pb.stdout)

    def test_13_keep13_opensta_layout_and_fail_closed_malformed(self):
        with tempfile.TemporaryDirectory(prefix="lde_k13_") as td:
            # OpenSTA leading-number layout including repeated negated arrival summary line.
            osta = _write_file(
                os.path.join(td, "osta.rpt"),
                "Startpoint: r0_reg (rising edge-triggered flip-flop clocked by clk)\n"
                "Endpoint: r1_reg (rising edge-triggered flip-flop clocked by clk)\n"
                "Path Group: clk\n"
                "Path Type: max\n"
                "Delay    Time   Description\n"
                "---------------------------------------------\n"
                " 0.00    0.00   clock clk (rise edge)\n"
                " 0.10    0.10 ^ r0_reg/Q (DFF_X1)\n"
                " 0.40    0.50 ^ u1/ZN (AND2_X1)\n"
                " 1.00    1.50 ^ u2/ZN (NAND2_X1)\n"
                " 0.00    1.50 ^ r1_reg/D (DFF_X1)\n"
                " 1.50           data arrival time\n"
                " 0.95           data required time\n"
                "-1.50           data arrival time\n"
                "-0.55           slack (VIOLATED)\n",
            )
            sr = sta_parser.parse_report_timing(osta)
            self.assertEqual(len(sr.paths), 1)
            p0 = sr.paths[0]
            self.assertAlmostEqual(p0.data_arrival_ns, 1.50, places=4)
            self.assertAlmostEqual(p0.slack_ns, -0.55, places=4)
            self.assertGreater(p0.comb_delay_ns, 1.0)

            # Truncated PrimeTime path fails closed and doctor exits non-zero.
            trunc = _write_file(
                os.path.join(td, "trunc.rpt"),
                "Startpoint: a\nEndpoint: r1_reg\nPath Group: reg2reg\nPath Type: max\n"
                "Point Incr Path\n"
                "a (in) 0.00 0.00 r\n"
                "u1/Z (AND2_X1) 0.41 0.41 r\n",
            )
            with self.assertRaises(sta_parser.STAParseError):
                sta_parser.parse_report_timing(trunc)
            pd = _run_lde(["doctor", "--sta-report", trunc, "--json"])
            self.assertNotEqual(pd.returncode, 0)

            # Malformed stage numbers in PrimeTime and OpenSTA layouts fail closed.
            bad_pt = _write_file(
                os.path.join(td, "bad_pt.rpt"),
                "Startpoint: a\nEndpoint: r1_reg\nPath Group: reg2reg\nPath Type: max\n"
                "Point Incr Path\n"
                "u1/Z (AND2_X1) 0.15 badnum r\n"
                "data arrival time 0.15\n"
                "slack (MET) 0.85\n",
            )
            with self.assertRaises(sta_parser.STAParseError):
                sta_parser.parse_report_timing(bad_pt)

            bad_osta = _write_file(
                os.path.join(td, "bad_osta.rpt"),
                "Startpoint: a\nEndpoint: r1_reg\nPath Group: clk\nPath Type: max\n"
                "Delay    Time   Description\n"
                "badnum  0.40 ^ u1/ZN (AND2_X1)\n"
                " 0.40           data arrival time\n"
                " 0.60           slack (MET)\n",
            )
            with self.assertRaises(sta_parser.STAParseError):
                sta_parser.parse_report_timing(bad_osta)

    def test_14_keep14_yosys_enable_and_sync_reset_cones(self):
        with tempfile.TemporaryDirectory(prefix="lde_k14_") as td:
            sv = _write_file(
                os.path.join(td, "en.sv"),
                "module en(input logic clk, input logic [7:0] a,b,c,d, output logic [7:0] q, r);\n"
                "  always_ff @(posedge clk) begin\n"
                "    if ((a + b) == c) q <= d;\n"
                "    if ((a + b) == c) r <= '0; else r <= d;\n"
                "  end\n"
                "endmodule\n",
            )
            stems = eval_harness.extract_yosys_rtl_truth([sv], "en")["stems"]
            self.assertGreater(stems["en.q"]["func_levels"], 0)
            self.assertGreater(stems["en.q"]["raw_levels"], 0)
            self.assertGreater(stems["en.r"]["func_levels"], 0)
            self.assertGreater(stems["en.r"]["raw_levels"], 0)

    def test_15_keep15_reject_nan_in_input_json(self):
        with tempfile.TemporaryDirectory(prefix="lde_k15_") as td:
            nan_j = _write_file(
                os.path.join(td, "nan.json"),
                '{"schema_version": 1, "metadata": {"total_paths": 2, "top_module": "top"}, "paths": ['
                '{"endpoint": "top.a_dpin", "total_fo4": 30.0, "comb_fo4": 28.5, "ff_overhead": 1.5, "stages": []},'
                '{"endpoint": "top.b_dpin", "total_fo4": NaN, "comb_fo4": NaN, "ff_overhead": 1.5, '
                '"stages": [{"operator": "And", "delay": NaN, "signal": "s"}]}]}\n',
            )
            sta_rpt = _write_file(
                os.path.join(td, "s.rpt"),
                "Startpoint: a\nEndpoint: a_reg\nPath Group: reg2reg\nPath Type: max\n"
                "Point Incr Path\n"
                "a (in) 0.00 0.00 r\n"
                "u1/Z (AND2_X1) 0.20 0.20 r\n"
                "a_reg/D (DFF_X1) 0.00 0.20 r\n"
                "data arrival time 0.20\n"
                "slack (MET) 0.80\n",
            )
            for subcmd in (
                ["summary", "--lde-json", nan_j, "--top-n", "1", "--json"],
                ["diff", "--before", nan_j, "--after", nan_j],
                ["explain", "--lde-json", nan_j, "--endpoint", "top.b_dpin"],
                ["sta", "--sta-report", sta_rpt, "--lde-json", nan_j, "--json"],
            ):
                p = _run_lde(subcmd)
                self.assertNotEqual(p.returncode, 0, f"{subcmd} unexpectedly exited 0: {p.stdout}")

            nan_paths = [{"endpoint": "top.b_dpin", "total_fo4": float("nan"), "stages": [{"delay": float("nan")}]}]
            with self.assertRaises(ValueError):
                ux_cli.validate_stage_sum_equation(nan_paths)
            with self.assertRaises(ValueError):
                ux_cli.classify_confidence_and_risk(nan_paths, threshold=10.0)

            nan_cfg = _write_file(os.path.join(td, "nan_cfg.json"), '{"macro_defines": [], "bad": NaN}\n')
            sv_cfg = _write_file(os.path.join(td, "c.sv"), "module top(input logic a, output logic y); assign y = a; endmodule\n")
            pc = _run_lde(["--top", "top", "--no-report", "--config", nan_cfg, sv_cfg])
            self.assertNotEqual(pc.returncode, 0, f"--config NaN unexpectedly exited 0: {pc.stdout}")


if __name__ == "__main__":
    unittest.main()
