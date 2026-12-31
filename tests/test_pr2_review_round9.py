#!/usr/bin/env python3
"""PR #2 Round 9 review regression suite (KEEP-28, KEEP-29, KEEP-30, KEEP-31)."""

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
    with tempfile.TemporaryDirectory(prefix="lde_pr2r9_") as td:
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
        t0 = time.monotonic()
        proc = subprocess.run(
            cmd, cwd=ROOT, env=env, capture_output=True, text=True, timeout=timeout_s
        )
        elapsed = time.monotonic() - t0
        data = None
        if os.path.isfile(out_j):
            with open(out_j, "r", encoding="utf-8") as fh:
                data = json.load(fh)
        return proc, data, elapsed


def _paths_by_ep(data):
    return {p["endpoint"]: p for p in (data or {}).get("paths") or []}


def _write_file(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    return path


class PR2ReviewRound9Test(unittest.TestCase):
    def test_01_keep28_overlapping_range_defaults_and_cache(self):
        with tempfile.TemporaryDirectory(prefix="lde_r9_k28_") as td:
            sv = _write_file(
                os.path.join(td, "keep28_ranges.sv"),
                "module ch_packed #(parameter int N=1)(input logic [31:0] a, b, d, output logic y, output logic y_lo);\n"
                "  logic [31:0] m;\n"
                "  always_comb begin\n"
                "    m[31:16] = a[15:0] * b[15:0];\n"
                "    m[15:0] = d[15:0];\n"
                "    for (int i = 0; i < 8 * N; i++) m[i] = d[i];\n"
                "  end\n"
                "  assign y = m[31] ^ a[0];\n"
                "  assign y_lo = m[15] ^ a[0];\n"
                "endmodule\n"
                "module ch_unpacked #(parameter int N=1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] u [4], t [4];\n"
                "  for (genvar i = 0; i < 4; i++) begin : L assign u[i] = a * b; end\n"
                "  always_comb begin\n"
                "    t[0:1] = u[0:1];\n"
                "    t[2:3] = u[2:3];\n"
                "    for (int i = 0; i < N; i++) t[i] = d;\n"
                "  end\n"
                "  assign y = t[3] ^ a;\n"
                "endmodule\n"
                "module ch_2d #(parameter int N=1)(input logic [31:0] a, b, d, output logic y);\n"
                "  logic [3:0][7:0] m;\n"
                "  always_comb begin\n"
                "    m[3:2] = a[15:0] * b[15:0];\n"
                "    m[1:0] = d[15:0];\n"
                "    for (int i = 0; i < N; i++) m[i] = d[7:0];\n"
                "  end\n"
                "  assign y = m[3][7];\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d,\n"
                "           output logic y0, y1, yl0, yl1, yu0, yu1, yd0, yd1);\n"
                "  logic [1:0] wy, wyl, wyd;\n"
                "  logic [31:0] wyu [2];\n"
                "  for (genvar g = 0; g < 2; g++) begin : G\n"
                "    ch_packed #(.N(g == 0 ? 1 : 4)) up(.a, .b, .d, .y(wy[g]), .y_lo(wyl[g]));\n"
                "    ch_unpacked #(.N(g == 0 ? 1 : 4)) uu(.a, .b, .d, .y(wyu[g]));\n"
                "    ch_2d #(.N(g == 0 ? 1 : 4)) ud(.a, .b, .d, .y(wyd[g]));\n"
                "  end\n"
                "  assign y0 = wy[0]; assign y1 = wy[1];\n"
                "  assign yl0 = wyl[0]; assign yl1 = wyl[1];\n"
                "  assign yu0 = wyu[0]; assign yu1 = wyu[1];\n"
                "  assign yd0 = wyd[0]; assign yd1 = wyd[1];\n"
                "endmodule\n",
            )
            p0, d0, _ = _run_lde_json([sv], "top", env_extra={"LDE_O1_MEMO": "0"})
            p1, d1, _ = _run_lde_json([sv], "top", env_extra={"LDE_O1_MEMO": "1"})
            self.assertEqual(p0.returncode, 0, p0.stderr)
            self.assertEqual(p1.returncode, 0, p1.stderr)
            self.assertEqual(
                json.dumps(d0["paths"], sort_keys=True),
                json.dumps(d1["paths"], sort_keys=True),
            )
            eps = _paths_by_ep(d0)
            self.assertAlmostEqual(eps["top.y0"]["comb_fo4"], 17.6, places=2)
            # Negative control: non-overlapping m[31:16] must not be walked by m[15].
            self.assertAlmostEqual(eps["top.yl0"]["comb_fo4"], 1.6, places=2)
            self.assertAlmostEqual(eps["top.yu0"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eps["top.yd0"]["comb_fo4"], 16.0, places=2)

            # Tier-3 cache invalidation when editing m[31:16] default range.
            cache_path = os.path.join(td, "lde.cache")
            sv_c = os.path.join(td, "cache_rng.sv")
            base_src = (
                "module ch #(parameter int N=1)(input logic [31:0] a, b, d, output logic y);\n"
                "  logic [31:0] m;\n"
                "  always_comb begin\n"
                "    m[31:16] = {RHS};\n"
                "    m[15:0] = d[15:0];\n"
                "    for (int i = 0; i < 8 * N; i++) m[i] = d[i];\n"
                "  end\n"
                "  assign y = m[31] ^ a[0];\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic y0, y1);\n"
                "  logic [1:0] w;\n"
                "  for (genvar g = 0; g < 2; g++) begin : G\n"
                "    ch #(.N(g == 0 ? 1 : 4)) u(.a, .b, .d, .y(w[g]));\n"
                "  end\n"
                "  assign y0 = w[0]; assign y1 = w[1];\n"
                "endmodule\n"
            )
            _write_file(sv_c, base_src.replace("{RHS}", "a[15:0] ^ b[15:0]"))
            pc1, dc1, _ = _run_lde_json([sv_c], "top", ("--cache", cache_path))
            self.assertEqual(pc1.returncode, 0, pc1.stderr)
            self.assertAlmostEqual(_paths_by_ep(dc1)["top.y0"]["comb_fo4"], 3.2, places=2)
            _write_file(sv_c, base_src.replace("{RHS}", "a[15:0] * b[15:0]"))
            pt3, dt3, _ = _run_lde_json([sv_c], "top", ("--cache", cache_path))
            pcold, dcold, _ = _run_lde_json([sv_c], "top", ("--no-cache",))
            self.assertEqual(pt3.returncode, 0, pt3.stderr)
            self.assertEqual(pcold.returncode, 0, pcold.stderr)
            self.assertAlmostEqual(_paths_by_ep(dt3)["top.y0"]["comb_fo4"], 17.6, places=2)
            self.assertEqual(
                json.dumps(dt3["paths"], sort_keys=True),
                json.dumps(dcold["paths"], sort_keys=True),
            )

            # 2D packed optional range m[3:2] over deeper m[3][7] write + Tier-3 cache edit,
            # and unpacked struct slice t[2:3] overlapped by point optional t[3].
            sv_2d = os.path.join(td, "cache_2d_opt_rng.sv")
            src_2d = (
                "module ch #(parameter int N=1)(input logic [31:0] a, b, d, output logic [15:0] y);\n"
                "  logic [3:0][7:0] m;\n"
                "  always_comb begin\n"
                "    m[3][7] = {RHS};\n"
                "    m[1:0] = d[15:0];\n"
                "    for (int i = 1; i < N; i++) m[3:2] = d[15:0];\n"
                "  end\n"
                "  assign y = m[3:2] ^ a[15:0];\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic [15:0] y0, y1);\n"
                "  logic [15:0] w [2];\n"
                "  for (genvar g = 0; g < 2; g++) begin : G\n"
                "    ch #(.N(g == 0 ? 1 : 2)) u(.a, .b, .d, .y(w[g]));\n"
                "  end\n"
                "  assign y0 = w[0]; assign y1 = w[1];\n"
                "endmodule\n"
            )
            c2d = os.path.join(td, "lde_2d.cache")
            _write_file(sv_2d, src_2d.replace("{RHS}", "a[0] ^ b[0]"))
            p2a, d2a, _ = _run_lde_json([sv_2d], "top", ("--cache", c2d))
            self.assertEqual(p2a.returncode, 0, p2a.stderr)
            self.assertAlmostEqual(_paths_by_ep(d2a)["top.y0"]["comb_fo4"], 3.2, places=2)
            _write_file(sv_2d, src_2d.replace("{RHS}", "^(a[15:0] * b[15:0])"))
            p2b, d2b, _ = _run_lde_json([sv_2d], "top", ("--cache", c2d))
            p2c, d2c, _ = _run_lde_json([sv_2d], "top", ("--no-cache",))
            self.assertEqual(p2b.returncode, 0, p2b.stderr)
            self.assertEqual(p2c.returncode, 0, p2c.stderr)
            self.assertAlmostEqual(_paths_by_ep(d2b)["top.y0"]["comb_fo4"], 23.6, places=2)
            self.assertEqual(
                json.dumps(d2b["paths"], sort_keys=True),
                json.dumps(d2c["paths"], sort_keys=True),
            )

            sv_st = _write_file(
                os.path.join(td, "st_unpacked_opt.sv"),
                "typedef struct packed { logic [31:0] f; logic [31:0] g; } s_t;\n"
                "module ch #(parameter int N=1)(input logic [31:0] a, b, d, output logic [63:0] y3, y1);\n"
                "  s_t u [4], t [4];\n"
                "  for (genvar i = 0; i < 4; i++) begin : L\n"
                "    assign u[i].f = a * b;\n"
                "    assign u[i].g = d;\n"
                "  end\n"
                "  always_comb begin\n"
                "    t[0:1] = '{'{f: d, g: d}, '{f: d, g: d}};\n"
                "    t[2:3] = u[2:3];\n"
                "    for (int i = 0; i < N; i++) t[i] = '{default: '0};\n"
                "  end\n"
                "  assign y3 = t[3] ^ {32'd0, a};\n"
                "  assign y1 = t[1] ^ {32'd0, a};\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic [63:0] y30, y10, y31, y11);\n"
                "  logic [63:0] w3 [2], w1 [2];\n"
                "  for (genvar g = 0; g < 2; g++) begin : G\n"
                "    ch #(.N(g == 0 ? 1 : 4)) u(.a, .b, .d, .y3(w3[g]), .y1(w1[g]));\n"
                "  end\n"
                "  assign y30 = w3[0]; assign y10 = w1[0];\n"
                "  assign y31 = w3[1]; assign y11 = w1[1];\n"
                "endmodule\n",
            )
            pst, dst, _ = _run_lde_json([sv_st], "top")
            self.assertEqual(pst.returncode, 0, pst.stderr)
            eps_st = _paths_by_ep(dst)
            self.assertAlmostEqual(eps_st["top.y30"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eps_st["top.y10"]["comb_fo4"], 1.6, places=2)

            # Original begin : A / begin : B collision forms (Round 19 reviewer request).
            sv_ab_packed = _write_file(
                os.path.join(td, "keep28_orig_ab_packed.sv"),
                "module ch_packed #(parameter int N=1)(input logic [31:0] a, b, d, output logic y, output logic y_lo);\n"
                "  logic [31:0] m;\n"
                "  always_comb begin\n"
                "    m[31:16] = a[15:0] * b[15:0];\n"
                "    m[15:0] = d[15:0];\n"
                "    for (int i = 0; i < 8 * N; i++) m[i] = d[i];\n"
                "  end\n"
                "  assign y = m[31] ^ a[0];\n"
                "  assign y_lo = m[15] ^ a[0];\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic y0, y1, yl0, yl1);\n"
                "  if (1) begin : A ch_packed #(.N(1)) up(.a, .b, .d, .y(y0), .y_lo(yl0)); end\n"
                "  if (1) begin : B ch_packed #(.N(4)) up(.a, .b, .d, .y(y1), .y_lo(yl1)); end\n"
                "endmodule\n",
            )
            pabp, dabp, _ = _run_lde_json([sv_ab_packed], "top")
            self.assertEqual(pabp.returncode, 0, pabp.stderr)
            eps_abp = _paths_by_ep(dabp)
            self.assertAlmostEqual(eps_abp["top.y0"]["comb_fo4"], 17.6, places=2)
            self.assertAlmostEqual(eps_abp["top.yl0"]["comb_fo4"], 17.6, places=2)

            sv_ab_st = _write_file(
                os.path.join(td, "keep28_orig_ab_st.sv"),
                "typedef struct packed { logic [31:0] f; logic [31:0] g; } s_t;\n"
                "module ch #(parameter int N=1)(input logic [31:0] a, b, d, output logic [63:0] y3, y1);\n"
                "  s_t u [4], t [4];\n"
                "  for (genvar i = 0; i < 4; i++) begin : L\n"
                "    assign u[i].f = a * b;\n"
                "    assign u[i].g = d;\n"
                "  end\n"
                "  always_comb begin\n"
                "    t[0:1] = '{'{f: d, g: d}, '{f: d, g: d}};\n"
                "    t[2:3] = u[2:3];\n"
                "    for (int i = 0; i < N; i++) t[i] = '{default: '0};\n"
                "  end\n"
                "  assign y3 = t[3] ^ {32'd0, a};\n"
                "  assign y1 = t[1] ^ {32'd0, a};\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic [63:0] y30, y10, y31, y11);\n"
                "  if (1) begin : A ch #(.N(1)) u(.a, .b, .d, .y3(y30), .y1(y10)); end\n"
                "  if (1) begin : B ch #(.N(4)) u(.a, .b, .d, .y3(y31), .y1(y11)); end\n"
                "endmodule\n",
            )
            pabs, dabs, _ = _run_lde_json([sv_ab_st], "top")
            self.assertEqual(pabs.returncode, 0, pabs.stderr)
            eps_abs = _paths_by_ep(dabs)
            self.assertAlmostEqual(eps_abs["top.y30"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eps_abs["top.y10"]["comb_fo4"], 21.6, places=2)

            if SRC not in sys.path:
                sys.path.insert(0, SRC)
            import fo4_state
            self.assertEqual(
                fo4_state.opt_overlapping_siblings("m[3:2]", ["m[3][7]", "m[1][7]", "m[2][0]"]),
                ["m[3][7]", "m[2][0]"],
            )
            self.assertEqual(
                fo4_state.opt_overlapping_siblings("t[3]", ["t[2:3].f", "t[0:1].f", "t[2:3].g"]),
                ["t[2:3].f", "t[2:3].g"],
            )
            self.assertEqual(
                fo4_state.opt_overlapping_siblings("t[3]", ["t[3].f", "t[2].f"]),
                [],
            )
            self.assertEqual(
                fo4_state.opt_overlapping_siblings("m[3:3]", ["m[3]", "m[3][7]", "m[2]"]),
                ["m[3]", "m[3][7]"],
            )
            self.assertEqual(
                fo4_state.opt_overlapping_siblings("m[3]", ["m[3:3]", "m[2:2]"]),
                ["m[3:3]"],
            )

    def test_02_keep29_while_dowhile_repeat_foreach_in_functions(self):
        with tempfile.TemporaryDirectory(prefix="lde_r9_k29_") as td:
            sv = _write_file(
                os.path.join(td, "keep29_loops.sv"),
                "module ch_rep #(parameter int N=1)(input logic [31:0] a, d, output logic [31:0] y);\n"
                "  function automatic logic [31:0] f_rep(input logic [31:0] x, z);\n"
                "    f_rep = x;\n"
                "    repeat (N) f_rep = f_rep + z;\n"
                "  endfunction\n"
                "  assign y = f_rep(a, d);\n"
                "endmodule\n"
                "module top #(parameter int N=4)(\n"
                "  input logic [3:0] k, input logic [31:0] a, d, input logic [1:0][3:0] mat,\n"
                "  output logic [5:0] y_fe, output logic [31:0] y_wh, y_dw, y_rep4, y_rep1, y_reprt, y_fe2d\n"
                ");\n"
                "  function automatic logic [5:0] popcnt(input logic [31:0] v);\n"
                "    popcnt = '0;\n"
                "    foreach (v[i]) popcnt = popcnt + v[i];\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_wh(input logic [31:0] x, z);\n"
                "    int i; f_wh = x; i = 0;\n"
                "    while (i < N) begin f_wh = f_wh + z; i = i + 1; end\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_dw(input logic [31:0] x, z);\n"
                "    int i; f_dw = x; i = 0;\n"
                "    do begin f_dw = f_dw + z; i = i + 1; end while (i < N);\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_reprt(input logic [3:0] cnt, input logic [31:0] x, z);\n"
                "    f_reprt = x;\n"
                "    repeat (cnt) f_reprt = f_reprt + z;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_fe2d(input logic [1:0][3:0] m, input logic [31:0] x);\n"
                "    f_fe2d = x;\n"
                "    foreach (m[i, j]) f_fe2d = f_fe2d + {31'd0, m[i][j]};\n"
                "  endfunction\n"
                "  ch_rep #(.N(4)) ur4(.a, .d, .y(y_rep4));\n"
                "  ch_rep #(.N(1)) ur1(.a, .d, .y(y_rep1));\n"
                "  assign y_fe = popcnt(a) ^ d[5:0];\n"
                "  assign y_wh = f_wh(a, d);\n"
                "  assign y_dw = f_dw(a, d);\n"
                "  assign y_reprt = f_reprt(k, a, d);\n"
                "  assign y_fe2d = f_fe2d(mat, a);\n"
                "endmodule\n",
            )
            proc, data, _ = _run_lde_json([sv], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertIn("top.y_fe", eps)
            self.assertGreaterEqual(eps["top.y_fe"]["comb_fo4"], 1.6)
            self.assertAlmostEqual(eps["top.y_wh"]["comb_fo4"], 10.0, places=2)
            self.assertAlmostEqual(eps["top.y_dw"]["comb_fo4"], 10.0, places=2)
            self.assertAlmostEqual(eps["top.y_rep4"]["comb_fo4"], 16.0, places=2)
            self.assertAlmostEqual(eps["top.y_rep1"]["comb_fo4"], 10.0, places=2)
            self.assertAlmostEqual(eps["top.y_reprt"]["comb_fo4"], 10.0, places=2)
            self.assertAlmostEqual(eps["top.y_fe2d"]["comb_fo4"], 10.0, places=2)
            for tag in ("foreach-loop", "while-loop", "do-while loop", "repeat-loop count unresolved"):
                self.assertIn(tag, proc.stdout)

            if SRC not in sys.path:
                sys.path.insert(0, SRC)
            import pyslang
            import ast_extract
            src_rep = "module m; function int f(int x, int z); f = x; repeat (4) f = f + z; endfunction endmodule"
            doc_rep = json.loads(pyslang.syntax.SyntaxTree.fromText(src_rep).root.to_json())
            def _find_kind(n, k):
                if isinstance(n, dict):
                    if n.get("kind") == k:
                        return n
                    for v in n.values():
                        r = _find_kind(v, k)
                        if r is not None:
                            return r
                elif isinstance(n, list):
                    for it in n:
                        r = _find_kind(it, k)
                        if r is not None:
                            return r
                return None
            loop_stmt = _find_kind(doc_rep, "LoopStatement")
            lv = {
                "f": {"kind": "IdentifierName", "identifier": {"text": "x"}},
                "z": {"kind": "IdentifierName", "identifier": {"text": "z"}},
            }
            seen_warns = []
            orig_warn = ast_extract._psig_warn_once
            ast_extract._psig_warn_once = lambda key, msg: seen_warns.append((key, msg))
            try:
                ast_extract._process_stmt_inline(loop_stmt, lv, {}, scope=[{}, {}, (None, {"N": 4})])
            finally:
                ast_extract._psig_warn_once = orig_warn
            add_depth = 0
            cur = lv["f"]
            while isinstance(cur, dict) and cur.get("kind") == "AddExpression":
                add_depth += 1
                cur = cur.get("left")
            self.assertEqual(add_depth, 4)
            self.assertEqual(cur.get("identifier", {}).get("text"), "x")
            self.assertFalse(any("repeat-unres" in str(k) for k, _ in seen_warns), seen_warns)

    def test_03_keep30_select_and_member_on_expr_locals(self):
        with tempfile.TemporaryDirectory(prefix="lde_r9_k30_") as td:
            sv = _write_file(
                os.path.join(td, "keep30.sv"),
                "module ch_div #(parameter int N=1)(input logic [31:0] a, b, d, output logic [7:0] y);\n"
                "  logic [31:0] m;\n"
                "  assign m = a * b;\n"
                "  function automatic logic [7:0] f(input logic [31:0] x, z);\n"
                "    logic [31:0] r;\n"
                "    r = x;\n"
                "    for (int i = 1; i < N; i++) r = z;\n"
                "    return r[7:0];\n"
                "  endfunction\n"
                "  assign y = f(m, d);\n"
                "endmodule\n"
                "module top #(parameter int N=4)(\n"
                "  input logic [2:0] sel, input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y_unres, y_div, y_rot,\n"
                "  output logic [7:0] y_xor, y_ploop, y_st, y_chain, y_dynsel\n"
                ");\n"
                "  typedef struct packed { logic [31:0] f; logic [31:0] g; } s_t;\n"
                "  logic [31:0] m;\n"
                "  assign m = a * b;\n"
                "  function automatic logic [7:0] f_unres(input logic [31:0] x, z, input logic [2:0] n);\n"
                "    logic [31:0] r;\n"
                "    r = x;\n"
                "    for (int i = 0; i < n; i++) r = z;\n"
                "    return r[7:0];\n"
                "  endfunction\n"
                "  function automatic logic [7:0] f_xor(input logic [31:0] x, z);\n"
                "    logic [31:0] r;\n"
                "    r = x;\n"
                "    r ^= z;\n"
                "    return r[7:0];\n"
                "  endfunction\n"
                "  function automatic logic [7:0] f_ploop(input logic [31:0] x, z);\n"
                "    logic [31:0] r;\n"
                "    r = x;\n"
                "    for (int i = 0; i < N; i++) r = r ^ z;\n"
                "    return r[7:0];\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_rot(input logic [31:0] x);\n"
                "    logic [31:0] r;\n"
                "    r = x;\n"
                "    for (int i = 0; i < N; i++) r = {r[30:0], r[31]};\n"
                "    return r;\n"
                "  endfunction\n"
                "  function automatic logic [7:0] f_st(input logic [31:0] x, z, input logic [2:0] n);\n"
                "    s_t r;\n"
                "    r = '{f: x, g: z};\n"
                "    for (int i = 0; i < n; i++) r = '{f: z, g: x};\n"
                "    return r.f[7:0];\n"
                "  endfunction\n"
                "  function automatic logic [7:0] f_chain(input logic [31:0] x, z, input logic [2:0] n);\n"
                "    s_t [1:0] r;\n"
                "    r = '{'{f: x, g: z}, '{f: x, g: z}};\n"
                "    for (int i = 0; i < n; i++) r = '{'{f: z, g: x}, '{f: z, g: x}};\n"
                "    return r[0].f;\n"
                "  endfunction\n"
                "  function automatic logic [7:0] f_dynsel(input logic [31:0] x, z, input logic [2:0] s);\n"
                "    logic [31:0] r;\n"
                "    r = x ^ z;\n"
                "    return {7'd0, r[s]};\n"
                "  endfunction\n"
                "  logic [7:0] wd [3];\n"
                "  for (genvar g = 0; g < 3; g++) begin : G\n"
                "    ch_div #(.N(g + 1)) u(.a, .b, .d, .y(wd[g]));\n"
                "  end\n"
                "  assign y_unres = f_unres(m, d, d[2:0]) ^ d;\n"
                "  assign y_div = wd[0] | wd[1] | wd[2];\n"
                "  assign y_xor = f_xor(m, d);\n"
                "  assign y_ploop = f_ploop(m, d);\n"
                "  assign y_rot = f_rot(m);\n"
                "  assign y_st = f_st(m, d, d[2:0]);\n"
                "  assign y_chain = f_chain(m, d, d[2:0]);\n"
                "  assign y_dynsel = f_dynsel(m, d, sel);\n"
                "endmodule\n",
            )
            proc, data, _ = _run_lde_json([sv], "top")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y_unres"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eps["top.y_div"]["comb_fo4"], 22.0, places=2)
            self.assertGreaterEqual(eps["top.y_xor"]["comb_fo4"], 20.0)
            self.assertGreaterEqual(eps["top.y_ploop"]["comb_fo4"], 20.0)
            self.assertAlmostEqual(eps["top.y_rot"]["comb_fo4"], 20.0, places=2)
            self.assertGreaterEqual(eps["top.y_st"]["comb_fo4"], 20.0)
            self.assertGreaterEqual(eps["top.y_chain"]["comb_fo4"], 20.0)
            self.assertGreaterEqual(eps["top.y_dynsel"]["comb_fo4"], 20.0)

            # Divergent instances with `^ d` match 22.6 FO4.
            sv_d = _write_file(
                os.path.join(td, "keep30_div226.sv"),
                "module ch #(parameter int N=1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] m;\n"
                "  assign m = a * b;\n"
                "  function automatic logic [7:0] f(input logic [31:0] x, z);\n"
                "    logic [31:0] r;\n"
                "    r = x;\n"
                "    for (int i = 1; i < N; i++) r = z;\n"
                "    return r[7:0];\n"
                "  endfunction\n"
                "  assign y = f(m, d) ^ d;\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] w [2];\n"
                "  for (genvar g = 0; g < 2; g++) begin : G\n"
                "    ch #(.N(g + 1)) u(.a, .b, .d, .y(w[g]));\n"
                "  end\n"
                "  assign y = w[0] | w[1];\n"
                "endmodule\n",
            )
            pd, dd, _ = _run_lde_json([sv_d], "top")
            self.assertEqual(pd.returncode, 0, pd.stderr)
            self.assertAlmostEqual(_paths_by_ep(dd)["top.y"]["comb_fo4"], 22.6, places=2)

            if SRC not in sys.path:
                sys.path.insert(0, SRC)
            import pyslang
            import ast_extract
            src_pkg = "module m(input int i); wire a = mypkg::P; wire b = mypkg::LUT[i]; endmodule"
            doc_pkg = json.loads(pyslang.syntax.SyntaxTree.fromText(src_pkg).root.to_json())
            scoped_nodes = []
            def _collect_scoped(n):
                if isinstance(n, dict):
                    if n.get("kind") == "ScopedName":
                        scoped_nodes.append(n)
                    for v in n.values():
                        _collect_scoped(v)
                elif isinstance(n, list):
                    for it in n:
                        _collect_scoped(it)
            _collect_scoped(doc_pkg)
            self.assertEqual(len(scoped_nodes), 2)
            vmap = {
                "mypkg": {
                    "kind": "BinaryExpression",
                    "left": ast_extract._int_literal_node(1),
                    "right": ast_extract._int_literal_node(2),
                },
                "i": ast_extract._int_literal_node(2),
            }
            sub_p = ast_extract._substitute_idents(scoped_nodes[0], vmap)
            sub_lut = ast_extract._substitute_idents(scoped_nodes[1], vmap)
            self.assertEqual(sub_p.get("kind"), "ScopedName")
            self.assertEqual(sub_p["left"].get("kind"), "IdentifierName")
            self.assertEqual(sub_p["left"]["identifier"].get("text"), "mypkg")
            self.assertEqual(sub_p["right"].get("identifier", {}).get("text"), "P")
            self.assertEqual(sub_lut.get("kind"), "ScopedName")
            self.assertEqual(sub_lut["left"].get("kind"), "IdentifierName")
            self.assertEqual(sub_lut["left"]["identifier"].get("text"), "mypkg")
            self.assertEqual(sub_lut["right"].get("kind"), "IdentifierSelectName")
            self.assertEqual(
                sub_lut["right"]["selectors"][0]["selector"]["expr"]["literal"]["text"],
                "2",
            )

    def test_04_keep31_termination_and_perf_on_branching_and_linear_loops(self):
        with tempfile.TemporaryDirectory(prefix="lde_r9_k31_") as td:
            crc_vals = {}
            for n_val in (1, 4, 16, 32):
                sv = _write_file(
                    os.path.join(td, f"crc_{n_val}.sv"),
                    f"module top #(parameter int N={n_val})(input logic [31:0] a, d, output logic [31:0] y);\n"
                    f"  function automatic logic [31:0] crc(input logic [31:0] x);\n"
                    f"    logic [31:0] c;\n"
                    f"    c = x;\n"
                    f"    for (int i = 0; i < N; i++) c = c[0] ? ((c >> 1) ^ 32'hEDB88320) : (c >> 1);\n"
                    f"    return c;\n"
                    f"  endfunction\n"
                    f"  assign y = crc(a ^ d);\n"
                    f"endmodule\n",
                )
                proc, data, elapsed = _run_lde_json([sv], "top", timeout_s=15)
                self.assertLess(elapsed, 5.0, (n_val, elapsed))
                eps = _paths_by_ep(data)
                self.assertIn("top.y", eps)
                crc_vals[n_val] = eps["top.y"]["comb_fo4"]
                self.assertEqual(proc.returncode, 0, (n_val, proc.stdout, proc.stderr))
                self.assertNotIn("tree-size cap", proc.stdout)
                self.assertNotIn("DAG-node cap", proc.stdout)
                self.assertNotIn("capped", eps["top.y"])
            self.assertLess(crc_vals[1], crc_vals[4])
            self.assertLess(crc_vals[4], crc_vals[16])
            self.assertLess(crc_vals[16], crc_vals[32])

            # Literal-bound CRC, conditional xor-accumulate, rotate, divergent covering CRC, and linear N=64.
            sv_cases = [
                ("lit_crc20", False,
                 "module top(input logic [31:0] a, d, output logic [31:0] y);\n"
                 "  function automatic logic [31:0] crc(input logic [31:0] x);\n"
                 "    logic [31:0] c; c = x;\n"
                 "    for (int i = 0; i < 20; i++) c = c[0] ? ((c >> 1) ^ 32'hEDB88320) : (c >> 1);\n"
                 "    return c;\n"
                 "  endfunction\n"
                 "  assign y = crc(a ^ d);\n"
                 "endmodule\n"),
                ("if_xor_20", False,
                 "module top #(parameter int N=20)(input logic [31:0] x, z, output logic [31:0] y);\n"
                 "  function automatic logic [31:0] f(input logic [31:0] a, b);\n"
                 "    logic [31:0] r; r = a;\n"
                 "    for (int i = 0; i < N; i++) if (a[i]) r = r ^ b;\n"
                 "    return r;\n"
                 "  endfunction\n"
                 "  assign y = f(x, z);\n"
                 "endmodule\n"),
                ("if_xor_32", False,
                 "module top #(parameter int N=32)(input logic [31:0] x, z, output logic [31:0] y);\n"
                 "  function automatic logic [31:0] f(input logic [31:0] a, b);\n"
                 "    logic [31:0] r; r = a;\n"
                 "    for (int i = 0; i < N; i++) if (a[i]) r = r ^ b;\n"
                 "    return r;\n"
                 "  endfunction\n"
                 "  assign y = f(x, z);\n"
                 "endmodule\n"),
                ("rot_20", False,
                 "module top #(parameter int N=20)(input logic [31:0] a, b, output logic [31:0] y);\n"
                 "  logic [31:0] m; assign m = a * b;\n"
                 "  function automatic logic [31:0] f(input logic [31:0] x);\n"
                 "    logic [31:0] r; r = x;\n"
                 "    for (int i = 0; i < N; i++) r = {r[30:0], r[31]};\n"
                 "    return r;\n"
                 "  endfunction\n"
                 "  assign y = f(m);\n"
                 "endmodule\n"),
                ("div_crc", False,
                 "module ch #(parameter int N=1)(input logic [31:0] a, d, output logic [31:0] y);\n"
                 "  function automatic logic [31:0] crc(input logic [31:0] x);\n"
                 "    logic [31:0] c; c = x;\n"
                 "    for (int i = 0; i < N; i++) c = c[0] ? ((c >> 1) ^ 32'hEDB88320) : (c >> 1);\n"
                 "    return c;\n"
                 "  endfunction\n"
                 "  assign y = crc(a ^ d);\n"
                 "endmodule\n"
                 "module top(input logic [31:0] a, d, output logic [31:0] y);\n"
                 "  logic [31:0] w [2];\n"
                 "  for (genvar g = 0; g < 2; g++) begin : G\n"
                 "    ch #(.N(g ? 16 : 1)) u(.a, .d, .y(w[g]));\n"
                 "  end\n"
                 "  assign y = w[0] | w[1];\n"
                 "endmodule\n"),
                ("linear_64", False,
                 "module top #(parameter int N=64)(input logic [31:0] a, d, output logic [31:0] y);\n"
                 "  function automatic logic [31:0] f(input logic [31:0] x, z);\n"
                 "    f = x;\n"
                 "    for (int i = 0; i < N; i++) f = f + z;\n"
                 "  endfunction\n"
                 "  assign y = f(a, d);\n"
                 "endmodule\n"),
                ("linear_600", False,
                 "module top(input logic [31:0] a, d, output logic [31:0] y);\n"
                 "  function automatic logic [31:0] f(input logic [31:0] x, z);\n"
                 "    f = x;\n"
                 "    for (int i = 0; i < 600; i++) f = f + z;\n"
                 "  endfunction\n"
                 "  assign y = f(a, d);\n"
                 "endmodule\n"),
                ("repeat_2000", "iter",
                 "module top(input logic [31:0] a, d, output logic [31:0] y);\n"
                 "  function automatic logic [31:0] f(input logic [31:0] x, z);\n"
                 "    f = x;\n"
                 "    repeat (2000) f = f + z;\n"
                 "  endfunction\n"
                 "  assign y = f(a, d);\n"
                 "endmodule\n"),
                ("xor_2000", "iter",
                 "module top(input logic [31:0] a, d, output logic [31:0] y);\n"
                 "  function automatic logic [31:0] f(input logic [31:0] x, z);\n"
                 "    logic [31:0] r; r = x;\n"
                 "    for (int i = 0; i < 2000; i++) r = r ^ z;\n"
                 "    return r;\n"
                 "  endfunction\n"
                 "  assign y = f(a, d);\n"
                 "endmodule\n"),
                ("helper_loop_256", False,
                 "module top(input logic [31:0] a, d, output logic [31:0] y);\n"
                 "  function automatic logic [31:0] helper(input logic [31:0] v, z);\n"
                 "    return v ^ z;\n"
                 "  endfunction\n"
                 "  function automatic logic [31:0] f(input logic [31:0] x, z);\n"
                 "    logic [31:0] r; r = x;\n"
                 "    for (int i = 0; i < 256; i++) r = helper(r, z);\n"
                 "    return r;\n"
                 "  endfunction\n"
                 "  assign y = f(a, d);\n"
                 "endmodule\n"),
            ]
            for tag, expect_cap, src in sv_cases:
                sv = _write_file(os.path.join(td, f"{tag}.sv"), src)
                proc, data, elapsed = _run_lde_json([sv], "top", timeout_s=15)
                self.assertLess(elapsed, 5.0, (tag, elapsed))
                eps = _paths_by_ep(data)
                self.assertIn("top.y", eps, tag)
                if expect_cap == "iter":
                    self.assertEqual(proc.returncode, 0, (tag, proc.stdout, proc.stderr))
                    self.assertIn("hit the 1024 cap", proc.stdout, tag)
                    self.assertIn("trailing conservative single walk", proc.stdout, tag)
                else:
                    self.assertEqual(proc.returncode, 0, (tag, proc.stdout, proc.stderr))
                    self.assertNotIn("DAG-node cap", proc.stdout, tag)
                    self.assertNotIn("capped", eps["top.y"], tag)
                if tag == "rot_20":
                    self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 20.0, places=2)
                elif tag == "linear_64":
                    # 65-operand Dadda/Wallace adder tree: CSA(10)+CPA 65-op = 30.0 FO4.
                    self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 30.0, places=2)
                    ops = [st.get("operator", "") for st in eps["top.y"].get("stages") or []]
                    self.assertIn("CSA(10)+CPA 65-op", ops)
                elif tag == "linear_600":
                    self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 40.0, places=2)
                elif tag == "repeat_2000":
                    self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 42.0, places=2)
                elif tag == "xor_2000":
                    self.assertGreater(eps["top.y"]["comb_fo4"], 100.0)
                elif tag == "helper_loop_256":
                    self.assertAlmostEqual(eps["top.y"]["comb_fo4"], 208.0, places=2)

            if SRC not in sys.path:
                sys.path.insert(0, SRC)
            import pyslang
            import ast_extract
            import const_eval
            src_hb = (
                "module top(input logic [31:0] a, output logic [31:0] y);\n"
                "  function automatic logic [31:0] helper(input logic [31:0] v);\n"
                "    logic [31:0] t;\n"
                "    t = v ^ 32'h5A5A5A5A;\n"
                "    return t + 32'd1;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f(input logic [31:0] x);\n"
                "    logic [31:0] c;\n"
                "    c = x;\n"
                "    for (int i = 0; i < 256; i++) c = helper(c);\n"
                "    return c;\n"
                "  endfunction\n"
                "  assign y = f(a);\n"
                "endmodule\n"
            )
            doc_hb = json.loads(pyslang.syntax.SyntaxTree.fromText(src_hb).root.to_json())
            fmap_hb = ast_extract.extract_function_decls(doc_hb)
            orig_cast = ast_extract.contains_cast_expression
            orig_sgn = ast_extract.contains_signed_syntax
            orig_esi = ast_extract._eval_select_index
            orig_ce_cast = const_eval.contains_cast_expression
            orig_ce_sgn = const_eval.contains_signed_syntax
            counts = {"cast": 0, "sgn": 0, "esi": 0}
            def _w_cast(n):
                counts["cast"] += 1
                return orig_cast(n)
            def _w_sgn(n):
                counts["sgn"] += 1
                return orig_sgn(n)
            def _w_esi(*a, **kw):
                counts["esi"] += 1
                return orig_esi(*a, **kw)
            ast_extract.contains_cast_expression = _w_cast
            ast_extract.contains_signed_syntax = _w_sgn
            ast_extract._eval_select_index = _w_esi
            const_eval.contains_cast_expression = _w_cast
            const_eval.contains_signed_syntax = _w_sgn
            sigs_hb = {}
            t0_hb = time.monotonic()
            try:
                ast_extract.walk_json_for_assignments(doc_hb, sigs_hb, [], fmap_hb, {})
            finally:
                ast_extract.contains_cast_expression = orig_cast
                ast_extract.contains_signed_syntax = orig_sgn
                ast_extract._eval_select_index = orig_esi
                const_eval.contains_cast_expression = orig_ce_cast
                const_eval.contains_signed_syntax = orig_ce_sgn
            dt_hb = time.monotonic() - t0_hb
            self.assertLess(dt_hb, 1.0, (dt_hb, counts))
            self.assertLessEqual(counts["cast"], 2, counts)
            self.assertLessEqual(counts["sgn"], 2, counts)
            self.assertLessEqual(counts["esi"], 2, counts)
            cur = sigs_hb["y"]
            ssa_env = {}
            adds = 0
            while isinstance(cur, dict):
                ck = cur.get("kind", "")
                if ck == "ArtificialSeqGraph":
                    for b in cur.get("bindings") or []:
                        sid = (b.get("slot_tag") or {}).get("text", "")
                        if sid:
                            ssa_env[sid] = b.get("expr")
                    cur = cur.get("result")
                elif ck == "ArtificialSsaSlot":
                    sid = (cur.get("slot_tag") or {}).get("text", "")
                    cur = ssa_env.pop(sid, None)
                elif ck == "AddExpression":
                    adds += 1
                    cur = cur.get("left")
                elif ck == "BinaryXorExpression":
                    cur = cur.get("left")
                else:
                    break
            self.assertEqual(adds, 256)

            src_hp = (
                "module top #(parameter int P = 3)(input logic [31:0] a, output logic [31:0] y);\n"
                "  function automatic logic [31:0] helper(input int v);\n"
                "    logic [31:0] r;\n"
                "    r = 32'd0;\n"
                "    for (int j = 0; j < v; j++) r = r + a;\n"
                "    return r;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f(input logic [31:0] x);\n"
                "    logic [31:0] acc;\n"
                "    acc = 32'd0;\n"
                "    for (int i = 0; i < 4; i++) acc = acc + helper(P + i);\n"
                "    return acc;\n"
                "  endfunction\n"
                "  assign y = f(a);\n"
                "endmodule\n"
            )
            doc_hp = json.loads(pyslang.syntax.SyntaxTree.fromText(src_hp).root.to_json())
            fmap_hp = ast_extract.extract_function_decls(doc_hp)
            pm_hp = ast_extract.extract_param_values(doc_hp)
            pt_hp = ast_extract.extract_param_types(doc_hp)
            sigs_hp = {}
            ast_extract.walk_json_for_assignments(doc_hp, sigs_hp, [], fmap_hp, pm_hp, param_types=pt_hp)
            def _count_a(n):
                if isinstance(n, dict):
                    if n.get("kind") == "IdentifierName" and n.get("identifier", {}).get("text") == "a":
                        return 1
                    return sum(_count_a(v) for v in n.values())
                if isinstance(n, list):
                    return sum(_count_a(it) for it in n)
                return 0
            self.assertEqual(_count_a(sigs_hp["y"]), 18)

    def test_05_determinism_sharding_and_memo_parity(self):
        with tempfile.TemporaryDirectory(prefix="lde_r9_det_") as td:
            sv = _write_file(
                os.path.join(td, "det_r9.sv"),
                "module ch #(parameter int N=1)(input logic [31:0] a, b, d,\n"
                "                                output logic y1, output logic [7:0] y2, output logic [31:0] y3);\n"
                "  logic [31:0] m;\n"
                "  always_comb begin\n"
                "    m[31:16] = a[15:0] * b[15:0];\n"
                "    m[15:0] = d[15:0];\n"
                "    for (int i = 0; i < 8 * N; i++) m[i] = d[i];\n"
                "  end\n"
                "  function automatic logic [7:0] f_sel(input logic [31:0] x, z);\n"
                "    logic [31:0] r; r = x; r ^= z;\n"
                "    return r[7:0];\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_crc(input logic [31:0] x);\n"
                "    logic [31:0] c; c = x;\n"
                "    for (int i = 0; i < 16; i++) c = c[0] ? ((c >> 1) ^ 32'hEDB88320) : (c >> 1);\n"
                "    return c;\n"
                "  endfunction\n"
                "  assign y1 = m[31] ^ a[0];\n"
                "  assign y2 = f_sel(a * b, d);\n"
                "  assign y3 = f_crc(a ^ d);\n"
                "endmodule\n"
                "module top(input logic [31:0] a, b, d,\n"
                "           output logic y1a, y1b, output logic [7:0] y2a, y2b, output logic [31:0] y3a, y3b);\n"
                "  if (1) begin : A ch #(.N(1)) u(.a, .b, .d, .y1(y1a), .y2(y2a), .y3(y3a)); end\n"
                "  if (1) begin : B ch #(.N(4)) u(.a, .b, .d, .y1(y1b), .y2(y2b), .y3(y3b)); end\n"
                "endmodule\n",
            )
            p_ref, d_ref, _ = _run_lde_json([sv], "top", ("--workers", "1"), {"PYTHONHASHSEED": "0"})
            self.assertEqual(p_ref.returncode, 0, p_ref.stderr)
            ref = json.dumps(d_ref["paths"], sort_keys=True)
            for args, env_ex in (
                (("--workers", "2"), {"PYTHONHASHSEED": "1"}),
                (("--workers", "4"), {"PYTHONHASHSEED": "0"}),
                (("--workers", "1"), {"LDE_O1_MEMO": "0"}),
                (("--workers", "1"), {"LDE_O1_MEMO": "1"}),
            ):
                p_r, d_r, _ = _run_lde_json([sv], "top", args, env_ex)
                self.assertEqual(p_r.returncode, 0, p_r.stderr)
                self.assertEqual(ref, json.dumps(d_r["paths"], sort_keys=True), (args, env_ex))


if __name__ == "__main__":
    unittest.main()
