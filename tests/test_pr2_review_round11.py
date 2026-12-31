#!/usr/bin/env python3
"""PR #2 Round 11 review regression suite (KEEP-32..37, NOTE-81)."""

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
    with tempfile.TemporaryDirectory(prefix="lde_pr2r11_") as td:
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


class PR2ReviewRound11Test(unittest.TestCase):
    def test_01_keep32_budget_trip_continues_and_determinism(self):
        with tempfile.TemporaryDirectory(prefix="lde_r11_k32_") as td:
            # 1. W=64 CRC-32 with post-loop multiplication (must keep top.y = 21.6, rc=0).
            sv_after = _write_file(
                os.path.join(td, "k32_after.sv"),
                "module top #(parameter int W=64)(\n"
                "  input logic [31:0] c0, a, input logic [W-1:0] d, output logic [31:0] y\n"
                ");\n"
                "  function automatic logic [31:0] f(input logic [31:0] c, input logic [W-1:0] x, input logic [31:0] z);\n"
                "    logic [31:0] r, t;\n"
                "    r = c;\n"
                "    for (int i = 0; i < W; i++)\n"
                "      r = {r[30:0], 1'b0} ^ ((r[31] ^ x[i]) ? 32'h04C11DB7 : 32'h0);\n"
                "    t = c * z;\n"
                "    return t ^ z;\n"
                "  endfunction\n"
                "  assign y = f(c0, d, a);\n"
                "endmodule\n",
            )
            pa, da, ea = _run_lde_json([sv_after], "top", timeout_s=15)
            self.assertEqual(pa.returncode, 0, (pa.stdout, pa.stderr))
            self.assertLess(ea, 8.0, ea)
            self.assertNotIn("[DEPTH-LIMIT]", pa.stdout + pa.stderr)
            self.assertAlmostEqual(_paths_by_ep(da)["top.y"]["comb_fo4"], 21.6, places=2)

            # 2. W=64 CRC-32 returning r itself (must keep rc=0 and > 150 FO4).
            sv_ret_r = _write_file(
                os.path.join(td, "k32_ret_r.sv"),
                "module top #(parameter int W=64)(\n"
                "  input logic [31:0] c0, input logic [W-1:0] d, output logic [31:0] y\n"
                ");\n"
                "  function automatic logic [31:0] f(input logic [31:0] c, input logic [W-1:0] x);\n"
                "    logic [31:0] r;\n"
                "    r = c;\n"
                "    for (int i = 0; i < W; i++)\n"
                "      r = {r[30:0], 1'b0} ^ ((r[31] ^ x[i]) ? 32'h04C11DB7 : 32'h0);\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = f(c0, d);\n"
                "endmodule\n",
            )
            pr, dr, er = _run_lde_json([sv_ret_r], "top", timeout_s=15)
            self.assertEqual(pr.returncode, 0, (pr.stdout, pr.stderr))
            self.assertLess(er, 8.0, er)
            self.assertGreater(_paths_by_ep(dr)["top.y"]["comb_fo4"], 150.0)

            # 3. Late-iteration side effect after trip must be covered by trailing single walk.
            sv_late = _write_file(
                os.path.join(td, "k32_late.sv"),
                "module top #(parameter int W=64)(\n"
                "  input logic [31:0] c0, a, input logic [W-1:0] d, output logic [31:0] y\n"
                ");\n"
                "  function automatic logic [31:0] f(input logic [31:0] c, input logic [W-1:0] x, input logic [31:0] z);\n"
                "    logic [31:0] r, extra;\n"
                "    r = c;\n"
                "    extra = 32'd0;\n"
                "    for (int i = 0; i < W; i++) begin\n"
                "      r = {r[30:0], 1'b0} ^ ((r[31] ^ x[i]) ? 32'h04C11DB7 : 32'h0);\n"
                "      if (i == 63) extra = c * z;\n"
                "    end\n"
                "    return extra;\n"
                "  endfunction\n"
                "  assign y = f(c0, d, a);\n"
                "endmodule\n",
            )
            pl, dl, el = _run_lde_json([sv_late], "top", timeout_s=15)
            self.assertEqual(pl.returncode, 0, (pl.stdout, pl.stderr))
            self.assertLess(el, 8.0, el)
            self.assertIn("top.y", _paths_by_ep(dl))
            self.assertGreaterEqual(_paths_by_ep(dl)["top.y"]["comb_fo4"], 20.0)

            # 4. 36-iter wide body + acc = acc * z matches flat GF(2) control and includes Mul.
            sv_s36 = _write_file(
                os.path.join(td, "k32_size36.sv"),
                "module top(input logic [31:0] a, d, output logic [31:0] y, y_ctrl);\n"
                "  function automatic logic [31:0] f(input logic [31:0] x, input logic [31:0] z);\n"
                "    logic [31:0] acc;\n"
                "    acc = x;\n"
                "    for (int i = 0; i < 36; i++)\n"
                "      acc = acc ^ (\n"
                "        (x + (i+1)) + (z + (i+2)) + (x ^ (i+3)) + (z ^ (i+4)) +\n"
                "        (x & (i+5)) + (z & (i+6)) + (x | (i+7)) + (z | (i+8)) +\n"
                "        (x - (i+9)) + (z - (i+10)) + (x + (z+i+11)) + (x ^ (z+i+12)) +\n"
                "        (x & (z+i+13)) + (x | (z+i+14)) + (x - (z+i+15)) + ((x+i) ^ (z+16)) +\n"
                "        ((x+i) & (z+17)) + ((x+i) | (z+18)) + ((x^i) + (z+19)) + ((x&i) + (z+20)) +\n"
                "        ((x|i) + (z+21)) + ((x-i) + (z+22)) + ((x+i) - (z+23)) + ((x^i) - (z+24))\n"
                "      );\n"
                "    acc = acc * z;\n"
                "    return acc;\n"
                "  endfunction\n"
                "  assign y = f(a, d);\n"
                "  logic [31:0] csum;\n"
                "  assign csum = (a + 1) + (d + 2) + (a ^ 3) + (d ^ 4) +\n"
                "                (a & 5) + (d & 6) + (a | 7) + (d | 8) +\n"
                "                (a - 9) + (d - 10) + (a + (d+11)) + (a ^ (d+12)) +\n"
                "                (a & (d+13)) + (a | (d+14)) + (a - (d+15)) + ((a+0) ^ (d+16)) +\n"
                "                ((a+0) & (d+17)) + ((a+0) | (d+18)) + ((a^0) + (d+19)) + ((a&0) + (d+20)) +\n"
                "                ((a|0) + (d+21)) + ((a-0) + (d+22)) + ((a+0) - (d+23)) + ((a^0) - (d+24));\n"
                "  assign y_ctrl = (a ^ csum) * d;\n"
                "endmodule\n",
            )
            ps, ds, es = _run_lde_json([sv_s36], "top", timeout_s=15)
            self.assertEqual(ps.returncode, 0, (ps.stdout, ps.stderr))
            self.assertLess(es, 8.0, es)
            eps_s = _paths_by_ep(ds)
            self.assertIn("top.y", eps_s)
            self.assertGreaterEqual(eps_s["top.y"]["comb_fo4"], eps_s["top.y_ctrl"]["comb_fo4"])
            ops_s = [st.get("operator", "") for st in eps_s["top.y"].get("stages") or []]
            self.assertIn("Mul", ops_s)

            # 5. Sibling call and enclosing caller post-call statement continue after trip.
            sv_sib = _write_file(
                os.path.join(td, "k32_sib.sv"),
                "module top #(parameter int W=64)(\n"
                "  input logic [31:0] c0, a, b, input logic [W-1:0] d,\n"
                "  output logic [31:0] y_sib, y_enc\n"
                ");\n"
                "  function automatic logic [31:0] crc(input logic [31:0] c, input logic [W-1:0] x);\n"
                "    logic [31:0] r;\n"
                "    r = c;\n"
                "    for (int i = 0; i < W; i++)\n"
                "      r = {r[30:0], 1'b0} ^ ((r[31] ^ x[i]) ? 32'h04C11DB7 : 32'h0);\n"
                "    return r;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] mul(input logic [31:0] p, q);\n"
                "    return p * q;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] outer(input logic [31:0] c, input logic [W-1:0] x, input logic [31:0] p, q);\n"
                "    logic [31:0] v, m;\n"
                "    v = crc(c, x);\n"
                "    m = p * q;\n"
                "    return v ^ m;\n"
                "  endfunction\n"
                "  assign y_sib = crc(c0, d) ^ mul(a, b);\n"
                "  assign y_enc = outer(c0, d, a, b);\n"
                "endmodule\n",
            )
            psb, dsb, esb = _run_lde_json([sv_sib], "top", timeout_s=15)
            self.assertEqual(psb.returncode, 0, (psb.stdout, psb.stderr))
            self.assertLess(esb, 8.0, esb)
            eps_sb = _paths_by_ep(dsb)
            self.assertGreaterEqual(eps_sb["top.y_sib"]["comb_fo4"], 21.6)
            self.assertGreaterEqual(eps_sb["top.y_enc"]["comb_fo4"], 21.6)

            # 6. NOTE-81: determinism on a budget-tripped run across workers, hashseed, memo, M3/W27, cache.
            cpath = os.path.join(td, "cap_det.cache")
            modes = (
                (("--workers", "1", "--no-cache"), {"PYTHONHASHSEED": "0"}),
                (("--workers", "2", "--no-cache"), {"PYTHONHASHSEED": "0"}),
                (("--workers", "1", "--no-cache"), {"PYTHONHASHSEED": "1"}),
                (("--workers", "1", "--no-cache"), {"LDE_O1_MEMO": "0"}),
                (("--workers", "1", "--no-cache"), {"LDE_W27_AGREE": "1", "LDE_M3_SHADOW": "1"}),
                (("--workers", "1", "--cache", cpath), {}),
                (("--workers", "1", "--cache", cpath), {}),
            )
            ref = None
            for args, env_x in modes:
                pm, dm, _ = _run_lde_json([sv_after], "top", extra_args=args, env_extra=env_x, timeout_s=15)
                self.assertEqual(pm.returncode, 0, (args, env_x, pm.stderr))
                cur = _canonical_paths(dm)
                if ref is None:
                    ref = cur
                else:
                    self.assertEqual(cur, ref, (args, env_x))

    def test_02_keep34_case_optional_writes(self):
        with tempfile.TemporaryDirectory(prefix="lde_r11_k34_") as td:
            sv = _write_file(
                os.path.join(td, "k34.sv"),
                "typedef struct packed { logic [31:0] f; logic [31:0] g; } s_t;\n"
                "module top(input logic [1:0] s, input logic en, input logic [3:0] n, input logic [31:0] a, b, d,\n"
                "           input logic [1:0] Q,\n"
                "           output logic [31:0] y_def, y_nodef, y_casez, y_uniq, y_if, y_for,\n"
                "           y_nest, y_lit, y_bit, y_fold, y_st, y_repn, y_rep0, y_whl, y_fe,\n"
                "           y_dow, y_full, y_full_blk);\n"
                "  logic [31:0] u [4];\n"
                "  for (genvar g = 0; g < 4; g++) begin : L assign u[g] = a * b; end\n"
                "  logic [31:0] t_def [4], t_nodef [4], t_casez [4], t_uniq [4];\n"
                "  logic [31:0] t_if [4], t_for [4], t_nest [4], t_lit [4], t_full [4];\n"
                "  logic [31:0] t_repn [4], t_rep0 [4], t_whl [4], t_fe [4], t_dow [4], t_full_blk [4];\n"
                "  s_t ts [4];\n"
                "  always_comb begin\n"
                "    t_def = u;\n"
                "    case (s) 2'd1: t_def[3] = d; default: ; endcase\n"
                "    t_nodef = u;\n"
                "    case (s) 2'd1: t_nodef[3] = d; endcase\n"
                "    t_casez = u;\n"
                "    casez (s) 2'b1?: t_casez[3] = d; default: ; endcase\n"
                "    t_uniq = u;\n"
                "    unique case (s) 2'd1: t_uniq[3] = d; default: ; endcase\n"
                "    t_if = u;\n"
                "    case (s) 2'd1: if (en) t_if[3] = d; default: t_if[3] = d; endcase\n"
                "    t_for = u;\n"
                "    for (int i = 0; i < 2; i++) case (s) 2'd1: t_for[3] = d; default: ; endcase\n"
                "    t_nest = u;\n"
                "    case (s) 2'd1: case (en) 1'b1: t_nest[3] = d; default: ; endcase default: ; endcase\n"
                "    t_lit = '{default: a * b};\n"
                "    case (s) 2'd1: t_lit[3] = d; default: ; endcase\n"
                "    for (int i = 0; i < 4; i++) begin ts[i].f = a * b; ts[i].g = d; end\n"
                "    case (s) 2'd1: ts[3].f = d; default: ; endcase\n"
                "    t_repn = u;\n"
                "    case (s) 2'd1: repeat (n) t_repn[3] = d; default: t_repn[3] = d; endcase\n"
                "    t_rep0 = u;\n"
                "    case (s) 2'd1: repeat (0) t_rep0[3] = d; default: t_rep0[3] = d; endcase\n"
                "    t_whl = u;\n"
                "    case (s) 2'd1: while (en) t_whl[3] = d; default: t_whl[3] = d; endcase\n"
                "    t_fe = u;\n"
                "    case (s) 2'd1: foreach (u[i]) t_fe[3] = d; default: t_fe[3] = d; endcase\n"
                "    t_dow = u;\n"
                "    case (s) 2'd1: do t_dow[3] = d; while (en); default: t_dow[3] = d; endcase\n"
                "    t_full = u;\n"
                "    case (s) 2'd1: t_full[3] = d; default: t_full[3] = d ^ 32'd1; endcase\n"
                "    t_full_blk = u;\n"
                "    case (s) 2'd1: begin : blk t_full_blk[3] = d; end default: t_full_blk[3] = d ^ 32'd1; endcase\n"
                "  end\n"
                "  assign y_def      = {24'd0, t_def[3][7:0]} ^ a;\n"
                "  assign y_nodef    = {24'd0, t_nodef[3][7:0]} ^ a;\n"
                "  assign y_casez    = {24'd0, t_casez[3][7:0]} ^ a;\n"
                "  assign y_uniq     = {24'd0, t_uniq[3][7:0]} ^ a;\n"
                "  assign y_if       = {24'd0, t_if[3][7:0]} ^ a;\n"
                "  assign y_for      = {24'd0, t_for[3][7:0]} ^ a;\n"
                "  assign y_nest     = {24'd0, t_nest[3][7:0]} ^ a;\n"
                "  assign y_lit      = {24'd0, t_lit[3][7:0]} ^ a;\n"
                "  assign y_bit      = {31'd0, t_def[3][5]} ^ a;\n"
                "  assign y_fold     = {24'd0, t_def[Q][7:0]} ^ a;\n"
                "  assign y_st       = {24'd0, ts[3].f[7:0]} ^ a;\n"
                "  assign y_repn     = {24'd0, t_repn[3][7:0]} ^ a;\n"
                "  assign y_rep0     = {24'd0, t_rep0[3][7:0]} ^ a;\n"
                "  assign y_whl      = {24'd0, t_whl[3][7:0]} ^ a;\n"
                "  assign y_fe       = {24'd0, t_fe[3][7:0]} ^ a;\n"
                "  assign y_dow      = {24'd0, t_dow[3][7:0]} ^ a;\n"
                "  assign y_full     = {24'd0, t_full[3][7:0]} ^ a;\n"
                "  assign y_full_blk = {24'd0, t_full_blk[3][7:0]} ^ a;\n"
                "endmodule\n",
            )
            proc, data, _ = _run_lde_json([sv], "top", timeout_s=20)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            for ep in (
                "top.y_def", "top.y_nodef", "top.y_casez", "top.y_uniq",
                "top.y_if", "top.y_for", "top.y_nest", "top.y_lit",
                "top.y_bit", "top.y_fold", "top.y_st",
                "top.y_repn", "top.y_rep0", "top.y_whl", "top.y_fe", "top.y_dow",
            ):
                self.assertIn(ep, eps, ep)
                exp_v = 23.3 if ep == "top.y_fold" else 21.6
                self.assertAlmostEqual(eps[ep]["comb_fo4"], exp_v, places=2, msg=ep)
            for fep in ("top.y_full", "top.y_full_blk"):
                self.assertIn(fep, eps, fep)
                self.assertLess(eps[fep]["comb_fo4"], 10.0, fep)
                ops_full = [st.get("operator", "") for st in eps[fep].get("stages") or []]
                self.assertNotIn("Mul", ops_full, fep)

            # Tier-3 cache invalidation when case-arm backing value changes.
            cpath = os.path.join(td, "k34.cache")
            svc = os.path.join(td, "k34_c.sv")
            tpl = (
                "module top(input logic [1:0] s, input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] u [4], t [4];\n"
                "  for (genvar g = 0; g < 4; g++) begin : L assign u[g] = @@SRC@@; end\n"
                "  always_comb begin\n"
                "    t = u;\n"
                "    case (s) 2'd1: t[3] = d; default: ; endcase\n"
                "  end\n"
                "  assign y = {24'd0, t[3][7:0]} ^ a;\n"
                "endmodule\n"
            )
            _write_file(svc, tpl.replace("@@SRC@@", "a * b"))
            p1, d1, _ = _run_lde_json([svc], "top", ("--cache", cpath), timeout_s=15)
            self.assertEqual(p1.returncode, 0, p1.stderr)
            self.assertAlmostEqual(_paths_by_ep(d1)["top.y"]["comb_fo4"], 21.6, places=2)
            _write_file(svc, tpl.replace("@@SRC@@", "d"))
            p2, d2, _ = _run_lde_json([svc], "top", ("--cache", cpath), timeout_s=15)
            pc, dc, _ = _run_lde_json([svc], "top", ("--no-cache",), timeout_s=15)
            self.assertEqual(p2.returncode, 0, p2.stderr)
            self.assertEqual(pc.returncode, 0, pc.stderr)
            self.assertAlmostEqual(_paths_by_ep(d2)["top.y"]["comb_fo4"], 1.6, places=2)
            self.assertEqual(_canonical_paths(d2), _canonical_paths(dc))

    def test_03_keep33_literal_subselect_dyn_and_overlapping_siblings(self):
        with tempfile.TemporaryDirectory(prefix="lde_r11_k33_") as td:
            sv = _write_file(
                os.path.join(td, "k33.sv"),
                "typedef struct packed { logic [31:0] f; logic [31:0] g; } s_t;\n"
                "module top(input logic en, input logic [1:0] s, input logic [31:0] a, b, d,\n"
                "           output logic [31:0] y_dyn, y0, y1, y2, y3, y4, y5,\n"
                "           y_disj, y_st_hit, y_st_disj);\n"
                "  logic [31:0] tdyn [4], t0 [4], t1 [4], t2 [4], t3 [4], t4 [4], t5 [4], mv;\n"
                "  s_t q [4];\n"
                "  assign mv = a * b;\n"
                "  always_comb begin\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      tdyn[i] = d; t0[i] = d; t1[i] = d; t2[i] = d; t3[i] = d;\n"
                "      t4[i] = d; t5[i] = d; q[i].f = d; q[i].g = d;\n"
                "    end\n"
                "    if (en) tdyn[s] = a * b;\n"
                "    t0[2][15:0] = mv >> 1;\n"
                "    if (en) t1[2][3] = mv[3];\n"
                "    if (en) t2[2][7:0] = mv[7:0];\n"
                "    t3[2][3] = mv[3];\n"
                "    t4[2][7:0] = d[7:0];\n"
                "    t4[2][3] = mv[3];\n"
                "    t5[2][7:0] = d[7:0];\n"
                "    if (en) t5[2][3] = mv[3];\n"
                "    q[2].f[15:0] = a * b;\n"
                "  end\n"
                "  assign y_dyn     = {24'd0, tdyn[3][7:0]} ^ a;\n"
                "  assign y0        = {24'd0, t0[2][7:0]} ^ a;\n"
                "  assign y1        = {24'd0, t1[2][7:0]} ^ a;\n"
                "  assign y2        = {31'd0, t2[2][3]} ^ a;\n"
                "  assign y3        = {24'd0, t3[2][7:0]} ^ a;\n"
                "  assign y4        = {24'd0, t4[2][7:0]} ^ a;\n"
                "  assign y5        = {24'd0, t5[2][7:0]} ^ a;\n"
                "  assign y_disj    = {16'd0, t0[2][31:16]} ^ a;\n"
                "  assign y_st_hit  = {24'd0, q[2].f[7:0]} ^ a;\n"
                "  assign y_st_disj = {24'd0, q[2].g[7:0]} ^ a;\n"
                "endmodule\n",
            )
            proc, data, _ = _run_lde_json([sv], "top", timeout_s=20)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            for ep in ("top.y_dyn", "top.y0", "top.y1", "top.y3", "top.y4", "top.y5", "top.y_st_hit"):
                self.assertIn(ep, eps, ep)
                self.assertAlmostEqual(eps[ep]["comb_fo4"], 21.6, places=2, msg=ep)
            self.assertIn("top.y2", eps)
            self.assertAlmostEqual(eps["top.y2"]["comb_fo4"], 23.3, places=2, msg="top.y2")
            self.assertAlmostEqual(eps["top.y_disj"]["comb_fo4"], 1.6, places=2)
            self.assertAlmostEqual(eps["top.y_st_disj"]["comb_fo4"], 1.6, places=2)

            # Parity across M3/W27 and --workers 2.
            pm, dm, _ = _run_lde_json(
                [sv], "top", extra_args=("--no-cache",),
                env_extra={"LDE_W27_AGREE": "1", "LDE_M3_SHADOW": "1"}, timeout_s=20,
            )
            pw, dw, _ = _run_lde_json([sv], "top", extra_args=("--workers", "2", "--no-cache"), timeout_s=20)
            self.assertEqual(pm.returncode, 0, pm.stderr)
            self.assertEqual(pw.returncode, 0, pw.stderr)
            for ep in ("top.y_dyn", "top.y0", "top.y1", "top.y2", "top.y3", "top.y4", "top.y5", "top.y_disj", "top.y_st_hit", "top.y_st_disj"):
                self.assertAlmostEqual(_paths_by_ep(dm)[ep]["comb_fo4"], eps[ep]["comb_fo4"], places=2, msg=("m3", ep))
                self.assertAlmostEqual(_paths_by_ep(dw)[ep]["comb_fo4"], eps[ep]["comb_fo4"], places=2, msg=("w2", ep))

            # Tier-3 cache invalidation for dynamic write, overlapping sibling write, and Site A direct key.
            cpath = os.path.join(td, "k33.cache")
            svc = os.path.join(td, "k33_c.sv")
            tpl = (
                "module top(input logic en, input logic [1:0] s, input logic [31:0] a, b, d,\n"
                "           output logic [31:0] y_dyn, y0, y4, output logic [7:0] y4_dir);\n"
                "  logic [31:0] tdyn [4], t0 [4], t4 [4], mv;\n"
                "  assign mv = a * b;\n"
                "  always_comb begin\n"
                "    for (int i = 0; i < 4; i++) begin tdyn[i] = d; t0[i] = d; t4[i] = d; end\n"
                "    @@DYN_STMT@@\n"
                "    @@SIB_STMT@@\n"
                "    t4[2][7:0] = d[7:0];\n"
                "    @@SITEA_STMT@@\n"
                "  end\n"
                "  assign y_dyn  = {24'd0, tdyn[3][7:0]} ^ a;\n"
                "  assign y0     = {24'd0, t0[2][7:0]} ^ a;\n"
                "  assign y4     = {24'd0, t4[2][7:0]} ^ a;\n"
                "  assign y4_dir = t4[2][7:0];\n"
                "endmodule\n"
            )
            def _render_k33(cfg):
                s = tpl
                for rk, rv in cfg.items():
                    s = s.replace(f"@@{rk}@@", rv)
                return s
            base_cfg = dict(DYN_STMT="", SIB_STMT="", SITEA_STMT="")
            edits = (
                ("DYN_STMT", "if (en) tdyn[s] = mv;", "top.y_dyn", 21.6),
                ("SIB_STMT", "t0[2][15:0] = mv[15:0];", "top.y0", 21.6),
                ("SITEA_STMT", "t4[2][3] = mv[3];", "top.y4", 21.6),
            )
            for ek, new_stmt, ep_nm, exp_v in edits:
                if os.path.exists(cpath):
                    os.remove(cpath)
                _write_file(svc, _render_k33(base_cfg))
                pi, di, _ = _run_lde_json([svc], "top", ("--cache", cpath), timeout_s=15)
                self.assertEqual(pi.returncode, 0, pi.stderr)
                self.assertAlmostEqual(_paths_by_ep(di)[ep_nm]["comb_fo4"], 1.6, places=2, msg=("init", ek))
                mod_cfg = dict(base_cfg)
                mod_cfg[ek] = new_stmt
                _write_file(svc, _render_k33(mod_cfg))
                pu, du, _ = _run_lde_json([svc], "top", ("--cache", cpath), timeout_s=15)
                pc, dc, _ = _run_lde_json([svc], "top", ("--no-cache",), timeout_s=15)
                self.assertEqual(pu.returncode, 0, pu.stderr)
                self.assertEqual(pc.returncode, 0, pc.stderr)
                self.assertAlmostEqual(_paths_by_ep(du)[ep_nm]["comb_fo4"], exp_v, places=2, msg=("upd", ek))
                self.assertEqual(_canonical_paths(du), _canonical_paths(dc), ek)
                if ek == "SITEA_STMT":
                    self.assertAlmostEqual(_paths_by_ep(du)["top.y4_dir"]["comb_fo4"], 20.0, places=2)
                    self.assertAlmostEqual(_paths_by_ep(du)["top.t4[2][3]"]["comb_fo4"], 20.0, places=2)

    def test_04_keep35_init_local_partial_write_diff_range_read(self):
        with tempfile.TemporaryDirectory(prefix="lde_r11_k35_") as td:
            sv = _write_file(
                os.path.join(td, "k35.sv"),
                "typedef struct packed { logic [31:0] r; logic [31:0] q; } s_t;\n"
                "module top(input logic [31:0] a, b, d, input logic [7:0] bin,\n"
                "           output logic [31:0] y_part, y_add3, y_st, y_st_whole, y_disj,\n"
                "           output logic [11:0] bcd);\n"
                "  logic [31:0] m;\n"
                "  assign m = a * b;\n"
                "  function automatic logic [31:0] f_part(input logic [31:0] x, input logic [31:0] z);\n"
                "    logic [31:0] r;\n"
                "    r = z;\n"
                "    r[7:0] = x[7:0];\n"
                "    r = {r[30:0], 1'b0};\n"
                "    return r;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_add3(input logic [31:0] x, input logic [31:0] z);\n"
                "    logic [31:0] r;\n"
                "    r = x;\n"
                "    if (r[3:0] >= 4'd5) r[3:0] = r[3:0] + z[3:0];\n"
                "    r = {r[30:0], 1'b0};\n"
                "    return r;\n"
                "  endfunction\n"
                "  function automatic logic [11:0] to_bcd(input logic [7:0] bv);\n"
                "    logic [19:0] sr;\n"
                "    sr = {12'd0, bv};\n"
                "    for (int i = 0; i < 8; i++) begin\n"
                "      if (sr[11:8] >= 4'd5) sr[11:8] = sr[11:8] + 4'd3;\n"
                "      if (sr[15:12] >= 4'd5) sr[15:12] = sr[15:12] + 4'd3;\n"
                "      if (sr[19:16] >= 4'd5) sr[19:16] = sr[19:16] + 4'd3;\n"
                "      sr = {sr[18:0], 1'b0};\n"
                "    end\n"
                "    return sr[19:8];\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_st(input logic [31:0] x, input logic [31:0] z);\n"
                "    s_t s;\n"
                "    s.r = z;\n"
                "    s.r[7:0] = x[7:0];\n"
                "    s.r = {s.r[30:0], 1'b0};\n"
                "    return s.r;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_st_whole(input logic [31:0] x, input logic [31:0] z);\n"
                "    s_t s;\n"
                "    s = {z, z};\n"
                "    s.r[7:0] = x[7:0];\n"
                "    s.r = {s.r[30:0], 1'b0};\n"
                "    return s.r;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_disj(input logic [31:0] x, input logic [31:0] z);\n"
                "    logic [31:0] r;\n"
                "    r = z;\n"
                "    r[7:0] = x[7:0];\n"
                "    return {31'd0, r[31]} ^ z;\n"
                "  endfunction\n"
                "  assign y_part     = f_part(m, d);\n"
                "  assign y_add3     = f_add3(a, d);\n"
                "  assign bcd        = to_bcd(bin);\n"
                "  assign y_st       = f_st(m, d);\n"
                "  assign y_st_whole = f_st_whole(m, d);\n"
                "  assign y_disj     = f_disj(m, d);\n"
                "endmodule\n",
            )
            proc, data, _ = _run_lde_json([sv], "top", timeout_s=20)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y_part"]["comb_fo4"], 20.0, places=2)
            self.assertGreaterEqual(eps["top.y_add3"]["comb_fo4"], 5.7)
            self.assertGreaterEqual(eps["top.bcd"]["comb_fo4"], 44.8)
            self.assertAlmostEqual(eps["top.y_st"]["comb_fo4"], 20.0, places=2)
            self.assertAlmostEqual(eps["top.y_st_whole"]["comb_fo4"], 20.0, places=2)
            self.assertAlmostEqual(eps["top.y_disj"]["comb_fo4"], 1.6, places=2)

    def test_05_keep36_procedural_loop_temp_no_gf2_cancel(self):
        with tempfile.TemporaryDirectory(prefix="lde_r11_k36_") as td:
            sv = _write_file(
                os.path.join(td, "k36.sv"),
                "module top(input logic [31:0] d, a, b, input logic [7:0] k, mask,\n"
                "           output logic [7:0] y_mod, y_for, y_xoreq, y_str, y_mask,\n"
                "           output logic [31:0] y_clmul, y_cancel);\n"
                "  logic [7:0] tm, tx, ts, tk;\n"
                "  logic [31:0] m, q;\n"
                "  assign m = a * b;\n"
                "  always_comb begin\n"
                "    y_mod = '0;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      tm = d[8*i +: 8];\n"
                "      y_mod = y_mod ^ tm;\n"
                "    end\n"
                "    y_for = '0;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      logic [7:0] tl;\n"
                "      tl = d[8*i +: 8];\n"
                "      y_for = y_for ^ tl;\n"
                "    end\n"
                "    y_xoreq = '0;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      tx = d[8*i +: 8];\n"
                "      y_xoreq ^= tx;\n"
                "    end\n"
                "    y_mask = '0;\n"
                "    for (int i = 0; i < 4; i++) begin\n"
                "      tk = d[8*i +: 8];\n"
                "      y_mask = y_mask ^ (tk & mask);\n"
                "    end\n"
                "    y_clmul = '0;\n"
                "    for (int i = 0; i < 8; i++) begin\n"
                "      q = k[i] ? (m << i) : 32'd0;\n"
                "      y_clmul = y_clmul ^ q;\n"
                "    end\n"
                "    ts = a[7:0];\n"
                "    y_str = ts;\n"
                "    ts = b[7:0];\n"
                "    y_str = y_str ^ ts;\n"
                "  end\n"
                "  assign y_cancel = m ^ m;\n"
                "endmodule\n",
            )
            proc, data, _ = _run_lde_json([sv], "top", timeout_s=20)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y_mod"]["comb_fo4"], 3.2, places=2)
            self.assertAlmostEqual(eps["top.y_for"]["comb_fo4"], 3.2, places=2)
            self.assertAlmostEqual(eps["top.y_xoreq"]["comb_fo4"], 3.2, places=2)
            self.assertGreaterEqual(eps["top.y_mask"]["comb_fo4"], 3.2)
            self.assertAlmostEqual(eps["top.y_clmul"]["comb_fo4"], 26.5, places=2)
            self.assertGreaterEqual(eps["top.y_str"]["comb_fo4"], 1.6)
            self.assertNotIn("top.y_cancel", eps)

    def test_06_keep37_concat_lhs_in_function(self):
        with tempfile.TemporaryDirectory(prefix="lde_r11_k37_") as td:
            sv = _write_file(
                os.path.join(td, "k37.sv"),
                "typedef struct packed { logic [15:0] p; logic [15:0] q; } s_t;\n"
                "module top(input logic [31:0] a, b, d,\n"
                "           output logic [31:0] y_mul, y_and, y_xor, y_3way, y_nest,\n"
                "           y_st, y_cs, y_arr);\n"
                "  function automatic logic [31:0] f_mul(input logic [31:0] x);\n"
                "    logic [15:0] h, l;\n"
                "    {h, l} = x;\n"
                "    return h * l;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_and(input logic [31:0] x);\n"
                "    logic [15:0] h, l;\n"
                "    {h, l} = x;\n"
                "    return {16'd0, h & l};\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_xor(input logic [31:0] x);\n"
                "    logic [15:0] h, l;\n"
                "    {h, l} = x;\n"
                "    return {16'd0, h ^ l};\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_3way(input logic [31:0] x);\n"
                "    logic [7:0] p, q; logic [15:0] r;\n"
                "    {p, q, r} = x;\n"
                "    return ({8'd0, p} * {8'd0, q}) ^ {16'd0, r};\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_nest(input logic [31:0] x);\n"
                "    logic [7:0] p, q; logic [15:0] r;\n"
                "    {p, {q, r}} = x;\n"
                "    return ({8'd0, p} * {8'd0, q}) ^ {16'd0, r};\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_st(input logic [31:0] x);\n"
                "    s_t r;\n"
                "    {r.p, r.q} = x;\n"
                "    return r.p * r.q;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_cs(input logic [31:0] x, input logic [31:0] z);\n"
                "    logic c;\n"
                "    logic [31:0] s;\n"
                "    {c, s} = x + z;\n"
                "    return s ^ {31'd0, c};\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_arr(input logic [31:0] x);\n"
                "    logic [15:0] arr [2];\n"
                "    for (int i = 1; i < 2; i++) {arr[i], arr[0]} = x;\n"
                "    return arr[1] * arr[0];\n"
                "  endfunction\n"
                "  assign y_mul  = f_mul(a ^ b);\n"
                "  assign y_and  = f_and(a ^ b);\n"
                "  assign y_xor  = f_xor(a ^ b);\n"
                "  assign y_3way = f_3way(a ^ b);\n"
                "  assign y_nest = f_nest(a ^ b);\n"
                "  assign y_st   = f_st(a ^ b);\n"
                "  assign y_cs   = f_cs(a * b, d);\n"
                "  assign y_arr  = f_arr(a ^ b);\n"
                "endmodule\n",
            )
            proc, data, _ = _run_lde_json([sv], "top", timeout_s=20)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y_mul"]["comb_fo4"], 21.6, places=2)
            self.assertGreaterEqual(eps["top.y_and"]["comb_fo4"], 2.6)
            self.assertAlmostEqual(eps["top.y_xor"]["comb_fo4"], 3.2, places=2)
            self.assertGreaterEqual(eps["top.y_3way"]["comb_fo4"], 27.2)
            self.assertGreaterEqual(eps["top.y_nest"]["comb_fo4"], 27.2)
            self.assertAlmostEqual(eps["top.y_st"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eps["top.y_cs"]["comb_fo4"], 31.6, places=2)
            self.assertAlmostEqual(eps["top.y_arr"]["comb_fo4"], 21.6, places=2)


if __name__ == "__main__":
    unittest.main()
