#!/usr/bin/env python3
"""PR #2 Round 2 review regression suite (KEEP-2/3/4/5/8/16/17/18, NOTE-18/23/24)."""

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

import const_eval
import incremental
import pyslang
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
    with tempfile.TemporaryDirectory(prefix="lde_pr2r2_") as td:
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


def _stage_ops(path_obj):
    return [str(st.get("operator", "")) for st in (path_obj or {}).get("stages") or []]


def _write_file(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    return path


class PR2ReviewRound2Test(unittest.TestCase):
    def test_01_keep2_sibling_dynamic_and_whole_and_cross_alias_writes(self):
        with tempfile.TemporaryDirectory(prefix="lde_r2_k2_") as td:
            sv_dyn = _write_file(
                os.path.join(td, "k2_dyn.sv"),
                "module top(input logic [31:0] p,q,r,a, input logic [1:0] s, output logic [31:0] y, output logic [31:0] y_dis);\n"
                "  logic [31:0] t [4];\n"
                "  logic [31:0] d [2];\n"
                "  logic [31:0] deep;\n"
                "  always_comb begin\n"
                "    for (int i = 0; i < 4; i++) t[i] = '0;\n"
                "    t[s] = a;\n"
                "    d[0] = '0;\n"
                "    d[1] = a;\n"
                "  end\n"
                "  assign deep = (p + q) * r;\n"
                "  assign y = deep & t[2];\n"
                "  assign y_dis = deep & d[0];\n"
                "endmodule\n",
            )
            p1, d1 = _run_lde_json([sv_dyn], "top")
            self.assertEqual(p1.returncode, 0, p1.stderr)
            eps1 = _paths_by_ep(d1)
            self.assertIn("top.y", eps1)
            self.assertGreaterEqual(eps1["top.y"]["comb_fo4"], 25.0)
            self.assertTrue(
                "top.y_dis" not in eps1 or eps1["top.y_dis"]["comb_fo4"] == 0.0
            )

            sv_whole = _write_file(
                os.path.join(td, "k2_whole.sv"),
                "module top(input logic [31:0] p,q,r,a, input logic s, output logic [15:0] y_whole, y_sl, output logic y_idx, output logic [31:0] y_md_dis, y_md_dyn, output logic [15:0] y_sa);\n"
                "  typedef struct packed { logic [15:0] hi; logic [15:0] lo; } s_t;\n"
                "  s_t t1, t2, t3;\n"
                "  s_t sa [2];\n"
                "  logic [31:0] m1 [2][4];\n"
                "  logic [31:0] m2 [2][4];\n"
                "  logic [31:0] deep;\n"
                "  assign deep = (p + q) * r;\n"
                "  always_comb begin t1.hi = '0; t1.lo = '0; t1 = a; end\n"
                "  assign y_whole = deep[15:0] & t1.lo;\n"
                "  always_comb begin t2.hi = '0; t2.lo = '0; t2[15:0] = a[15:0]; end\n"
                "  assign y_sl = deep[15:0] & t2.lo;\n"
                "  always_comb begin t3 = '0; t3.lo = a[15:0]; end\n"
                "  assign y_idx = deep[0] & t3[0];\n"
                "  always_comb begin m1[0][1] = '0; m1[0][2] = a; end\n"
                "  assign y_md_dis = deep & m1[0][1];\n"
                "  always_comb begin m2[0][1] = '0; m2[0][s] = a; end\n"
                "  assign y_md_dyn = deep & m2[0][1];\n"
                "  always_comb begin sa[0].hi = '0; sa[0].lo = '0; sa[0][15:0] = a[15:0]; end\n"
                "  assign y_sa = deep[15:0] & sa[0].lo;\n"
                "endmodule\n",
            )
            p2, d2 = _run_lde_json([sv_whole], "top")
            self.assertEqual(p2.returncode, 0, p2.stderr)
            eps2 = _paths_by_ep(d2)
            for ep in ("top.y_whole", "top.y_sl", "top.y_idx", "top.y_md_dyn", "top.y_sa"):
                self.assertIn(ep, eps2, ep)
                self.assertGreaterEqual(eps2[ep]["comb_fo4"], 25.0, ep)
            self.assertEqual(eps2.get("top.y_md_dis", {}).get("comb_fo4", 0.0), 0.0)

    def test_02_keep3_case_subject_and_wildcard_eq_unsigned_context(self):
        with tempfile.TemporaryDirectory(prefix="lde_r2_k3_") as td:
            sv = _write_file(
                os.path.join(td, "k3.sv"),
                "module top(\n"
                "  input logic signed as,\n"
                "  input logic [15:0] p, q,\n"
                "  input logic [31:0] u,\n"
                "  output logic [31:0] y_case, y_case_mix, y_if, y_weq, y_wne, y_add0, y_sub0, y_sgn\n"
                ");\n"
                "  logic [31:0] s;\n"
                "  assign s = p * q;\n"
                "  always_comb case (as >>> s) 32'd0: y_case = u; default: y_case = ~u; endcase\n"
                "  always_comb case (as >>> s) 32'sd0: y_case_mix = u; 32'd1: y_case_mix = u + 32'd1; default: y_case_mix = ~u; endcase\n"
                "  always_comb if (as >>> s) y_if = u; else y_if = ~u;\n"
                "  assign y_weq = ((as >>> s) ==? 32'd1) ? u : ~u;\n"
                "  assign y_wne = ((as >>> s) !=? 32'd1) ? u : ~u;\n"
                "  assign y_add0 = (as >>> s) + 32'd0;\n"
                "  assign y_sub0 = (as >>> s) - 32'd0;\n"
                "  assign y_sgn = as >>> s;\n"
                "endmodule\n",
            )
            proc, data = _run_lde_json([sv], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            for ep in ("top.y_case", "top.y_case_mix", "top.y_if", "top.y_weq", "top.y_wne", "top.y_add0", "top.y_sub0"):
                self.assertIn(ep, eps, ep)
                self.assertGreaterEqual(eps[ep]["comb_fo4"], 20.0, ep)
                self.assertTrue(any("Mul" in op for op in _stage_ops(eps[ep])), (ep, _stage_ops(eps[ep])))
            # Signed assignment RHS keeps wire shortcut (comb_fo4 == 0.0, filtered from report).
            self.assertEqual(eps.get("top.y_sgn", {}).get("comb_fo4", 0.0), 0.0)

    def test_03_keep4_sv_width_and_signedness_const_cond_pruning(self):
        with tempfile.TemporaryDirectory(prefix="lde_r2_k4_") as td:
            sv1 = _write_file(
                os.path.join(td, "k4_cast.sv"),
                "module top(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  always_comb begin\n"
                "    y = a;\n"
                "    for (int i = 1; i < 2; i++)\n"
                "      if ((2'(i) + 2'd3) == 2'd0) y = a * b;\n"
                "  end\n"
                "endmodule\n",
            )
            sv2 = _write_file(
                os.path.join(td, "k4_gen.sv"),
                "module top(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  for (genvar i = 3; i < 4; i++) begin : g\n"
                "    localparam logic [1:0] K = i;\n"
                "    if (K + 2'd1 == 2'd0) assign y = a * b;\n"
                "    else assign y = {8'd0, a};\n"
                "  end\n"
                "endmodule\n",
            )
            sv3 = _write_file(
                os.path.join(td, "k4_uns.sv"),
                "module top(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  localparam int unsigned N = 0;\n"
                "  always_comb begin\n"
                "    y = a;\n"
                "    for (int i = 0; i < 1; i++)\n"
                "      if (N - 1 > 0) y = a * b;\n"
                "  end\n"
                "endmodule\n",
            )
            sv4 = _write_file(
                os.path.join(td, "k4_ctx_w.sv"),
                "module top(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  always_comb begin\n"
                "    y = a;\n"
                "    for (int i = 1; i < 2; i++)\n"
                "      if (((2'(i) + 2'd3) + 4'd1) == 4'd5) y = a * b;\n"
                "  end\n"
                "endmodule\n",
            )
            sv5 = _write_file(
                os.path.join(td, "k4_cgen_mix.sv"),
                "module top(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  for (genvar g = 0; g < 1; g++) begin : gl\n"
                "    case (2'sd3)\n"
                "      32'd3: assign y = a * b;\n"
                "      default: assign y = {8'd0, a};\n"
                "    endcase\n"
                "  end\n"
                "endmodule\n",
            )
            sv6 = _write_file(
                os.path.join(td, "k4_widen_if.sv"),
                "module top(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  always_comb begin\n"
                "    y = a;\n"
                "    for (int i = 1; i < 2; i++)\n"
                "      if (4'(2'(i) + 2'd3) == 4'd4) y = a * b;\n"
                "  end\n"
                "endmodule\n",
            )
            sv7 = _write_file(
                os.path.join(td, "k4_widen_gen.sv"),
                "module top(input logic [31:0] a, b, output logic [31:0] y);\n"
                "  for (genvar g = 0; g < 1; g++) begin : gl\n"
                "    if (4'(2'd3 + 2'd1) == 4'd4) assign y = a * b;\n"
                "    else assign y = {8'd0, a};\n"
                "  end\n"
                "endmodule\n",
            )
            for sv in (sv1, sv2, sv3, sv4, sv5, sv6, sv7):
                proc, data = _run_lde_json([sv], "top")
                self.assertEqual(proc.returncode, 0, proc.stderr)
                eps = _paths_by_ep(data)
                self.assertIn("top.y", eps, sv)
                self.assertGreaterEqual(eps["top.y"]["comb_fo4"], 20.0, sv)
                self.assertTrue(any("Mul" in op for op in _stage_ops(eps["top.y"])), sv)

            # Widening CastExpression & SignedCastExpression parity vs pyslang 11.0.0.
            cast_cases = [
                "8'(2'd3 + 2'd1)",
                "8'(2'sd1 + 2'sd1)",
                "8'(2'd3 << 1)",
                "4'(2'd3 + 2'd1) == 4'd4",
                "int'(2'd3 + 2'd1)",
                "int'(2'sd1 + 2'sd1)",
                "byte'(2'd3 + 2'd1)",
                "signed'(int'(2'd3 + 2'd1))",
                "int'(1'b1 + 1'b1) == 2",
                "8'(2'sd3 >> 1)",
                "8'(2'd1 - 2'd2)",
                "int'(2'd1 - 2'd2)",
                "16'(8'(2'd3 + 2'd1) + 2'd1)",
                "8'(2'(2'd3 + 2'd1))",
                "8'(~2'd0)",
                "8'(-2'd1)",
                "8'(2'd1 ? (2'd3 + 2'd1) : 2'd0)",
                "unsigned'(2'sd3 >>> 1)",
                "4'(unsigned'(2'sd3 >>> 1))",
                "4'(signed'(2'd1 + 2'd1))",
                "4'(signed'(2'd3 + 2'd1))",
            ]
            sv_cast = (
                "module m;\n"
                + "".join(f"  localparam P{i} = {c};\n" for i, c in enumerate(cast_cases))
                + "endmodule\n"
            )
            tree = pyslang.syntax.SyntaxTree.fromText(sv_cast)
            comp = pyslang.ast.Compilation()
            comp.addSyntaxTree(tree)
            root = comp.getRoot().topInstances[0].body
            ast_j = json.loads(tree.root.to_json())
            for i, c in enumerate(cast_cases):
                sym = root.lookupName(f"P{i}")
                w, is_s = sym.type.bitWidth, sym.type.isSigned
                expected = int(sym.value.value)
                if is_s and expected >= (1 << (w - 1)):
                    expected -= 1 << w
                expr = ast_j["members"][i]["parameter"]["declarators"][0]["initializer"]["expr"]
                self.assertEqual(const_eval.eval_const_sv_cond(expr), expected, c)

            # NOTE-B: standalone _eval_const_int rejects signed overflow.
            tree_ovf = pyslang.syntax.SyntaxTree.fromText(
                "module m; localparam int A = 2'sd1 + 2'sd1; localparam int B = 2'sd1 << 1; endmodule"
            )
            ovf_j = json.loads(tree_ovf.root.to_json())
            expr_a = ovf_j["members"][0]["parameter"]["declarators"][0]["initializer"]["expr"]
            expr_b = ovf_j["members"][1]["parameter"]["declarators"][0]["initializer"]["expr"]
            self.assertIsNone(const_eval._eval_const_int(expr_a))
            self.assertIsNone(const_eval._eval_const_int(expr_b))

    def test_04_keep5_task_and_void_cast_and_bare_task_disable_decoded_mux(self):
        with tempfile.TemporaryDirectory(prefix="lde_r2_k5_") as td:
            sv_task = _write_file(
                os.path.join(td, "k5_task.sv"),
                "module top(input logic [3:0] a,b, input logic [7:0] d0,d1,d2,d3,d4, output logic [7:0] y);\n"
                "  logic [3:0] s;\n"
                "  task automatic ld(input logic [3:0] v, output logic [3:0] o); o = v; endtask\n"
                "  always_comb begin\n"
                "    y = d0;\n"
                "    ld(a, s); if (s == 4'd0) y = d1;\n"
                "    ld(b, s); if (s == 4'd1) y = d2;\n"
                "    ld(a ^ b, s); if (s == 4'd2) y = d3;\n"
                "    ld(a & b, s); if (s == 4'd3) y = d4;\n"
                "  end\n"
                "endmodule\n",
            )
            sv_named = _write_file(
                os.path.join(td, "k5_named.sv"),
                "module top(input logic [3:0] a,b, input logic [7:0] d0,d1,d2,d3,d4, output logic [7:0] y);\n"
                "  logic [3:0] s;\n"
                "  task automatic ld(input logic [3:0] v, output logic [3:0] o); o = v; endtask\n"
                "  always_comb begin\n"
                "    y = d0;\n"
                "    ld(.v(a), .o(s)); if (s == 4'd0) y = d1;\n"
                "    ld(.v(b), .o(s)); if (s == 4'd1) y = d2;\n"
                "    ld(.v(a ^ b), .o(s)); if (s == 4'd2) y = d3;\n"
                "    ld(.v(a & b), .o(s)); if (s == 4'd3) y = d4;\n"
                "  end\n"
                "endmodule\n",
            )
            sv_void = _write_file(
                os.path.join(td, "k5_void.sv"),
                "module top(input logic [3:0] a,b, input logic [7:0] d0,d1,d2,d3,d4, output logic [7:0] y);\n"
                "  logic [3:0] s;\n"
                "  function automatic logic f(input logic [3:0] v, output logic [3:0] o); o = v; return 1'b1; endfunction\n"
                "  always_comb begin\n"
                "    y = d0;\n"
                "    void'(f(a, s)); if (s == 4'd0) y = d1;\n"
                "    void'(f(b, s)); if (s == 4'd1) y = d2;\n"
                "    void'(f(a ^ b, s)); if (s == 4'd2) y = d3;\n"
                "    void'(f(a & b, s)); if (s == 4'd3) y = d4;\n"
                "  end\n"
                "endmodule\n",
            )
            sv_bare = _write_file(
                os.path.join(td, "k5_bare.sv"),
                "module top(input logic [3:0] a,b, input logic [7:0] d0,d1,d2,d3,d4, output logic [7:0] y);\n"
                "  logic [3:0] s;\n"
                "  task automatic bump; s = b; endtask\n"
                "  always_comb begin\n"
                "    y = d0; s = a;\n"
                "    if (s == 4'd0) y = d1;\n"
                "    bump;\n"
                "    if (s == 4'd1) y = d2;\n"
                "    if (s == 4'd2) y = d3;\n"
                "    if (s == 4'd3) y = d4;\n"
                "  end\n"
                "endmodule\n",
            )
            sv_sys = _write_file(
                os.path.join(td, "k5_sys.sv"),
                "module top(input logic [3:0] a, input logic [7:0] d0,d1,d2,d3,d4, output logic [7:0] y);\n"
                "  always_comb begin\n"
                "    y = d0;\n"
                "    $display(\"%d\", a);\n"
                "    if (a == 4'd0) y = d1;\n"
                "    else if (a == 4'd1) y = d2;\n"
                "    else if (a == 4'd2) y = d3;\n"
                "    else if (a == 4'd3) y = d4;\n"
                "  end\n"
                "endmodule\n",
            )
            for sv in (sv_task, sv_named, sv_void, sv_bare):
                proc, data = _run_lde_json([sv], "top")
                self.assertEqual(proc.returncode, 0, proc.stderr)
                ep = _paths_by_ep(data)["top.y"]
                ops = _stage_ops(ep)
                self.assertFalse(any("decoded" in op for op in ops), (sv, ops))
                self.assertTrue(any("priority" in op for op in ops), (sv, ops))
            p_sys, d_sys = _run_lde_json([sv_sys], "top")
            self.assertEqual(p_sys.returncode, 0, p_sys.stderr)
            self.assertTrue(any("decoded" in op for op in _stage_ops(_paths_by_ep(d_sys)["top.y"])))

    def test_05_keep8_deleted_include_during_parse_skips_cache(self):
        with tempfile.TemporaryDirectory(prefix="lde_r2_k8_") as td:
            inc = os.path.join(td, "inc")
            os.makedirs(inc)
            defs = _write_file(os.path.join(inc, "defs.svh"), "`define OP &\n")
            big_lines = [
                "`include \"defs.svh\"",
                "module top(input logic clk, input logic [15:0] a, b, output logic [15:0] q);",
                "  always_ff @(posedge clk) q <= a `OP b;",
                "endmodule",
                "module unused_big(input logic [7:0] x, output logic [7:0] y);",
            ]
            # Make parse take noticeably longer than the unlink race window.
            for idx in range(4500):
                big_lines.append(f"  logic w_{idx}; assign w_{idx} = x[{idx % 8}] ^ x[{(idx + 1) % 8}];")
            big_lines.append("  assign y = {8{w_4499}};")
            big_lines.append("endmodule")
            big_sv = _write_file(os.path.join(td, "big2.sv"), "\n".join(big_lines) + "\n")
            cache_p = os.path.join(td, "r.ldec")
            out1 = os.path.join(td, "r1.json")
            out2 = os.path.join(td, "r2.json")
            outc = os.path.join(td, "rc.json")
            log1_p = os.path.join(td, "r1.log")

            env = os.environ.copy()
            env["PYTHONDONTWRITEBYTECODE"] = "1"
            with open(log1_p, "w", encoding="utf-8") as log1:
                p1 = subprocess.Popen(
                    [
                        sys.executable, "-B", os.path.join(SRC, "lde.py"),
                        "--no-report", "--top", "top", "--terminal-only",
                        "--cache", cache_p, "--format", "json", "-o", out1,
                        "-I", inc, big_sv,
                    ],
                    cwd=ROOT, env=env, stdout=log1, stderr=subprocess.STDOUT,
                )
                removed = False
                import time
                deadline = time.monotonic() + 30.0
                while p1.poll() is None and time.monotonic() < deadline:
                    if not removed:
                        with open(log1_p, "r", encoding="utf-8") as rf:
                            if "Parsing & Elaborating" in rf.read():
                                time.sleep(0.05)
                                if os.path.exists(defs):
                                    os.unlink(defs)
                                    removed = True
                                    break
                    time.sleep(0.005)
                rc1 = p1.wait(timeout=60)
            self.assertEqual(rc1, 0)
            with open(log1_p, "r", encoding="utf-8") as rf:
                log1_txt = rf.read()
            if removed:
                self.assertTrue(
                    "modified during parse" in log1_txt or "modified during run" in log1_txt,
                    log1_txt,
                )
                self.assertFalse(os.path.exists(cache_p))

            # Deterministic direct test of collect_loaded_files and real_file_buffer_path.
            _write_file(defs, "`define OP &\n")
            d = pyslang.driver.Driver()
            d.addStandardArgs()
            self.assertTrue(d.parseCommandLine(f"lde --single-unit -I {inc} {big_sv}"))
            self.assertTrue(d.processOptions())
            d.parseAllSources()
            comp = d.createCompilation()
            sm = comp.sourceManager
            for bid in sm.getAllBuffers():
                fp = os.fspath(sm.getFullPath(bid))
                if fp == "." or fp.startswith("<"):
                    self.assertEqual(incremental.real_file_buffer_path(sm, bid), "")
            os.unlink(defs)
            with self.assertRaises(FileNotFoundError):
                incremental.collect_loaded_files(comp, sm, [big_sv], [], None, None)

            # Recreate defs.svh with * and verify run2 matches cold (never stale &).
            _write_file(defs, "`define OP *\n")
            p2 = _run_lde([
                "--no-report", "--top", "top", "--terminal-only",
                "--cache", cache_p, "--format", "json", "-o", out2,
                "-I", inc, big_sv,
            ])
            pc = _run_lde([
                "--no-report", "--top", "top", "--terminal-only",
                "--no-cache", "--format", "json", "-o", outc,
                "-I", inc, big_sv,
            ])
            self.assertEqual(p2.returncode, 0, p2.stderr)
            self.assertEqual(pc.returncode, 0, pc.stderr)
            with open(out2, "r", encoding="utf-8") as f2, open(outc, "r", encoding="utf-8") as fc:
                j2, jc = json.load(f2), json.load(fc)
            self.assertEqual(
                _paths_by_ep(j2)["top.q_dpin"]["comb_fo4"],
                _paths_by_ep(jc)["top.q_dpin"]["comb_fo4"],
            )
            self.assertGreaterEqual(_paths_by_ep(j2)["top.q_dpin"]["comb_fo4"], 15.0)

    def test_06_keep16_and_note24_popcount_init_and_pred_guards(self):
        with tempfile.TemporaryDirectory(prefix="lde_r2_k16_") as td:
            sv_nonconst = _write_file(
                os.path.join(td, "k16_nc.sv"),
                "module top(input logic [31:0] a, b, input logic [15:0] v, output logic [31:0] y);\n"
                "  always_comb begin\n"
                "    y = a * b;\n"
                "    for (int i = 0; i < 16; i++) if (v[i]) y = y + 1;\n"
                "  end\n"
                "endmodule\n",
            )
            sv_zero = _write_file(
                os.path.join(td, "k16_zero.sv"),
                "module top(input logic [15:0] v, output logic [31:0] y);\n"
                "  always_comb begin\n"
                "    y = '0;\n"
                "    for (int i = 0; i < 16; i++) if (v[i]) y = y + 1;\n"
                "  end\n"
                "endmodule\n",
            )
            sv_cond = _write_file(
                os.path.join(td, "k16_cond.sv"),
                "module top(input logic en, input logic [15:0] v, input logic [31:0] a, b, output logic [31:0] y);\n"
                "  always_comb begin\n"
                "    y = '0;\n"
                "    if (en) for (int i = 0; i < 16; i++) if (v[i]) y = y + 1;\n"
                "  end\n"
                "endmodule\n",
            )
            sv_pred_acc = _write_file(
                os.path.join(td, "n24_pred.sv"),
                "module top(input logic [15:0] v, input logic [4:0] m, output logic [4:0] cnt);\n"
                "  always_comb begin\n"
                "    cnt = '0;\n"
                "    for (int i = 0; i < 16; i++) if (v[i] && cnt < m) cnt = cnt + 1;\n"
                "  end\n"
                "endmodule\n",
            )
            p_nc, d_nc = _run_lde_json([sv_nonconst], "top")
            p_z, d_z = _run_lde_json([sv_zero], "top")
            p_c, d_c = _run_lde_json([sv_cond], "top")
            p_pa, d_pa = _run_lde_json([sv_pred_acc], "top")
            for pr in (p_nc, p_z, p_c, p_pa):
                self.assertEqual(pr.returncode, 0, pr.stderr)
            ep_nc = _paths_by_ep(d_nc)["top.y"]
            self.assertGreaterEqual(ep_nc["comb_fo4"], 25.0)
            self.assertTrue(any("Mul" in op for op in _stage_ops(ep_nc)))
            self.assertFalse(any("Popcount" in op for op in _stage_ops(ep_nc)))

            ep_z = _paths_by_ep(d_z)["top.y"]
            self.assertTrue(any("Popcount" in op for op in _stage_ops(ep_z)))

            ep_c = _paths_by_ep(d_c)["top.y"]
            self.assertFalse(any("Popcount" in op for op in _stage_ops(ep_c)))

            ep_pa = _paths_by_ep(d_pa)["top.cnt"]
            self.assertFalse(any("Popcount" in op for op in _stage_ops(ep_pa)))

    def test_07_keep17_bus_dedup_terminal_index_only(self):
        with tempfile.TemporaryDirectory(prefix="lde_r2_k17_") as td:
            sv = _write_file(
                os.path.join(td, "bd.sv"),
                "module top(input logic clk, input logic [7:0] a, b, output logic [3:0] y);\n"
                "  logic [3:0] q;\n"
                "  always_ff @(posedge clk) begin\n"
                "    q[0] <= a[0] & b[0];\n"
                "    q[1] <= a[1] ^ b[1];\n"
                "    q[2] <= (a * b) > 8'd9;\n"
                "    q[3] <= (a + b) > 8'd3;\n"
                "  end\n"
                "  assign y = q;\n"
                "endmodule\n",
            )
            bd_json = os.path.join(td, "bd.json")
            p_run = _run_lde([
                "--no-report", "--top", "top", "--terminal-only",
                "--format", "json", "-o", bd_json, sv,
            ])
            self.assertEqual(p_run.returncode, 0, p_run.stderr)

            rpt_lines = []
            for bit, slack in ((0, "0.90"), (1, "0.90"), (2, "0.40"), (3, "0.30")):
                rpt_lines.extend([
                    f"Startpoint: a_reg[{bit}] (rising edge-triggered flip-flop clocked by clk)",
                    f"Endpoint: q_reg[{bit}] (rising edge-triggered flip-flop clocked by clk)",
                    "Path Group: clk",
                    "Path Type: max",
                    "Point   Incr   Path",
                    "--------------------------------",
                    "clock clk (rise edge) 0.00 0.00",
                    "data arrival time 0.50",
                    f"data required time {float(slack) + 0.50:.2f}",
                    f"slack (MET) {slack}",
                    "",
                ])
            rpt = _write_file(os.path.join(td, "bd.rpt"), "\n".join(rpt_lines))
            p_sta = _run_lde([
                "sta", "--sta-report", rpt, "--lde-json", bd_json, "--bus-dedup",
            ])
            self.assertEqual(p_sta.returncode, 0, p_sta.stderr)
            self.assertIn("matched=1/1", p_sta.stdout)

            # Non-terminal hierarchy index mismatch must still fail closed even with bus_dedup=True.
            trie = sta_align.EndpointPrefixTree(["top.u_c[0].q[2]_dpin"])
            res = trie.align_endpoint("u_c[5]/q_reg[3]/D", bus_dedup=True)
            self.assertNotEqual(res["status"], "matched")

    def test_08_keep18_unconstrained_path_skipped_not_fatal(self):
        with tempfile.TemporaryDirectory(prefix="lde_r2_k18_") as td:
            rpt_ok_unc = _write_file(
                os.path.join(td, "ok_unc.rpt"),
                "Startpoint: a_reg (rising edge-triggered flip-flop clocked by clk)\n"
                "Endpoint: q_reg[0] (rising edge-triggered flip-flop clocked by clk)\n"
                "Path Group: clk\n"
                "Path Type: max\n"
                "Point   Incr   Path\n"
                "----\n"
                "clock clk (rise edge) 0.00 0.00\n"
                "data arrival time 0.50\n"
                "data required time 1.00\n"
                "slack (MET) 0.50\n\n"
                "Startpoint: in1 (input port)\n"
                "Endpoint: out1 (output port)\n"
                "Path Group: (none)\n"
                "Path Type: max\n"
                "Point   Incr   Path\n"
                "----\n"
                "input external delay 0.00 0.00 f\n"
                "in1 (in) 0.00 0.00 f\n"
                "u9/Z (BUFX1) 0.30 0.30 f\n"
                "out1 (out) 0.00 0.30 f\n"
                "data arrival time 0.30\n"
                "----\n"
                "(Path is unconstrained)\n",
            )
            parsed = sta_parser.parse_report_timing(rpt_ok_unc)
            self.assertEqual(len(parsed.paths), 1)
            self.assertEqual(parsed.skipped_checks.get("unconstrained"), 1)

            rpt_unc_no_arr = _write_file(
                os.path.join(td, "unc_no_arr.rpt"),
                "Startpoint: in1 (input port)\n"
                "Endpoint: out1 (output port)\n"
                "Path Group: (none)\n"
                "Path Type: max\n"
                "Point   Incr   Path\n"
                "----\n"
                "in1 (in) 0.00 0.00 f\n"
                "(Path is unconstrained)\n",
            )
            with self.assertRaises(sta_parser.STAParseError):
                sta_parser.parse_report_timing(rpt_unc_no_arr)

            rpt_trunc = _write_file(
                os.path.join(td, "trunc.rpt"),
                "Startpoint: in1 (input port)\n"
                "Endpoint: out1 (output port)\n"
                "Path Group: (none)\n"
                "Path Type: max\n"
                "Point   Incr   Path\n"
                "----\n"
                "in1 (in) 0.00 0.00 f\n"
                "data arrival time 0.30\n",
            )
            with self.assertRaises(sta_parser.STAParseError):
                sta_parser.parse_report_timing(rpt_trunc)

    def test_09_note18_two_token_slang_flags_allow_warm_cache(self):
        with tempfile.TemporaryDirectory(prefix="lde_r2_n18_") as td:
            sv = _write_file(
                os.path.join(td, "t.sv"),
                "module top(input logic clk, input logic [7:0] a, b, output logic [7:0] q);\n"
                "  always_ff @(posedge clk) q <= a + b;\n"
                "endmodule\n",
            )
            cache_p = os.path.join(td, "n18.ldec")
            out1 = os.path.join(td, "o1.json")
            out2 = os.path.join(td, "o2.json")
            common = [
                "--no-report", "--top", "top", "--terminal-only", "--cache", cache_p,
                "--format", "json", "--std", "1800-2017", "--timescale", "1ns/1ps",
                "--compat", "vcs", "--error-limit", "5", "-j", "1", sv,
            ]
            p1 = _run_lde(common + ["-o", out1])
            self.assertEqual(p1.returncode, 0, p1.stderr)
            self.assertNotIn("bypassed due to glob or non-regular source path", p1.stdout + p1.stderr)
            self.assertTrue(os.path.isfile(cache_p))
            p2 = _run_lde(common + ["-o", out2])
            self.assertEqual(p2.returncode, 0, p2.stderr)
            self.assertIn("Tier-1 warm hit", p2.stdout + p2.stderr)

    def test_10_note23_ux_cli_huge_int_and_null_stage_delay_no_traceback(self):
        with tempfile.TemporaryDirectory(prefix="lde_r2_n23_") as td:
            huge_j = _write_file(
                os.path.join(td, "huge.json"),
                '{"schema_version": 1, "paths": [{"endpoint": "top.y", "total_fo4": ' + str(10 ** 400) + ', "stages": []}]}',
            )
            null_j = _write_file(
                os.path.join(td, "null.json"),
                '{"schema_version": 1, "paths": [{"endpoint": "top.y", "total_fo4": 1.0, "stages": [{"delay": null, "operator": "And"}]}]}',
            )
            p1 = _run_lde(["summary", "--lde-json", huge_j])
            self.assertEqual(p1.returncode, 1)
            self.assertNotIn("Traceback", p1.stderr)
            p2 = _run_lde(["diff", "--before", null_j, "--after", null_j])
            self.assertEqual(p2.returncode, 1)
            self.assertNotIn("Traceback", p2.stderr)


if __name__ == "__main__":
    unittest.main()
