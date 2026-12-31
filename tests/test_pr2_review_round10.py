#!/usr/bin/env python3
"""PR #2 Round 10 review regression suite (KEEP-30, KEEP-31, KEEP-32, NOTE-71)."""

import json
import os
import resource
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")


def _run_lde_json(sv_files, top, extra_args=(), env_extra=None, timeout_s=60):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r10_") as td:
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
        ru0 = resource.getrusage(resource.RUSAGE_CHILDREN)
        proc = subprocess.run(
            cmd, cwd=ROOT, env=env, capture_output=True, text=True, timeout=timeout_s
        )
        ru1 = resource.getrusage(resource.RUSAGE_CHILDREN)
        elapsed = (ru1.ru_utime - ru0.ru_utime) + (ru1.ru_stime - ru0.ru_stime)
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


class PR2ReviewRound10Test(unittest.TestCase):
    def test_01_keep30a_select_distinctness_and_no_gf2_cancel(self):
        with tempfile.TemporaryDirectory(prefix="lde_r10_k30a_") as td:
            sv = _write_file(
                os.path.join(td, "k30a.sv"),
                "typedef struct packed { logic [31:0] p; logic [31:0] q; } s_t;\n"
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  input logic [31:0] w [4],\n"
                "  input s_t s0, s1,\n"
                "  output logic [7:0] y_xor_mul, y_xor_mul_ctrl, y_xor_in, y_xor_in_ctrl,\n"
                "  output logic [15:0] y_w2_in, y_w2_mul,\n"
                "  output logic y_and_mul, y_and_mul_ctrl, y_same_slice,\n"
                "  output logic [31:0] y_lfsr, y_st_mem\n"
                ");\n"
                "  logic [31:0] m, wm [4];\n"
                "  assign m = a * b;\n"
                "  assign wm[2] = a * b;\n"
                "  function automatic logic [7:0] f_xor_slice(input logic [31:0] x, z);\n"
                "    logic [31:0] r;\n"
                "    r = x;\n"
                "    r ^= z;\n"
                "    return r[15:8] ^ r[7:0];\n"
                "  endfunction\n"
                "  function automatic logic [7:0] f_same_slice(input logic [31:0] x, z);\n"
                "    logic [31:0] r;\n"
                "    r = x;\n"
                "    r ^= z;\n"
                "    return r[15:8] ^ r[15:8];\n"
                "  endfunction\n"
                "  function automatic logic [15:0] f_hi_lo(input logic [31:0] x);\n"
                "    return x[31:16] ^ x[15:0];\n"
                "  endfunction\n"
                "  function automatic logic f_and_bits(input logic [31:0] x, z);\n"
                "    logic [31:0] r;\n"
                "    r = x;\n"
                "    r &= z;\n"
                "    return r[3] ^ r[5];\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_lfsr16(input logic [31:0] seed);\n"
                "    logic [31:0] s;\n"
                "    s = seed;\n"
                "    for (int i = 0; i < 16; i++)\n"
                "      s = {s[30:0], s[31] ^ s[21] ^ s[1] ^ s[0]};\n"
                "    return s;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_st_xor(input s_t x, z);\n"
                "    s_t r;\n"
                "    r = x ^ z;\n"
                "    return r.p ^ r.q;\n"
                "  endfunction\n"
                "  logic [31:0] c_xm, c_xi, c_am;\n"
                "  assign c_xm = m ^ d;\n"
                "  assign c_xi = a ^ d;\n"
                "  assign c_am = m & d;\n"
                "  assign y_xor_mul = f_xor_slice(m, d);\n"
                "  assign y_xor_mul_ctrl = c_xm[15:8] ^ c_xm[7:0];\n"
                "  assign y_xor_in = f_xor_slice(a, d);\n"
                "  assign y_xor_in_ctrl = c_xi[15:8] ^ c_xi[7:0];\n"
                "  assign y_w2_in = f_hi_lo(w[2]);\n"
                "  assign y_w2_mul = f_hi_lo(wm[2]);\n"
                "  assign y_and_mul = f_and_bits(m, d);\n"
                "  assign y_and_mul_ctrl = c_am[3] ^ c_am[5];\n"
                "  assign y_same_slice = f_same_slice(m, d);\n"
                "  assign y_lfsr = f_lfsr16(a);\n"
                "  assign y_st_mem = f_st_xor(s0, s1);\n"
                "endmodule\n",
            )
            proc, data, elapsed = _run_lde_json([sv], "top", timeout_s=15)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertLess(elapsed, 5.0)
            eps = _paths_by_ep(data)
            self.assertIn("top.y_xor_mul", eps)
            self.assertAlmostEqual(
                eps["top.y_xor_mul"]["comb_fo4"],
                eps["top.y_xor_mul_ctrl"]["comb_fo4"],
                places=2,
            )
            self.assertIn("top.y_xor_in", eps)
            self.assertAlmostEqual(
                eps["top.y_xor_in"]["comb_fo4"],
                eps["top.y_xor_in_ctrl"]["comb_fo4"],
                places=2,
            )
            self.assertAlmostEqual(eps["top.y_w2_in"]["comb_fo4"], 1.6, places=2)
            self.assertAlmostEqual(eps["top.y_w2_mul"]["comb_fo4"], 21.6, places=2)
            self.assertIn("top.y_and_mul", eps)
            self.assertAlmostEqual(
                eps["top.y_and_mul"]["comb_fo4"],
                eps["top.y_and_mul_ctrl"]["comb_fo4"],
                places=2,
            )
            # Negative control: identical slice XOR cancels cleanly.
            self.assertNotIn("top.y_same_slice", eps)
            # 16-iter LFSR must not vanish and must be at least 4.8 FO4.
            self.assertIn("top.y_lfsr", eps)
            self.assertGreaterEqual(eps["top.y_lfsr"]["comb_fo4"], 4.8)
            # Distinct struct member accesses on an expression must not cancel.
            self.assertIn("top.y_st_mem", eps)
            self.assertAlmostEqual(eps["top.y_st_mem"]["comb_fo4"], 3.2, places=2)

    def test_02_keep30b_runtime_index_dynsel_billing(self):
        with tempfile.TemporaryDirectory(prefix="lde_r10_k30b_") as td:
            sv = _write_file(
                os.path.join(td, "k30b.sv"),
                "module top(\n"
                "  input logic [31:0] a, b, d,\n"
                "  input logic [31:0] w [4],\n"
                "  input logic [4:0] k,\n"
                "  output logic y_in, y_in_ctrl, y_mul, y_mul_ctrl, y_w2\n"
                ");\n"
                "  logic [31:0] m, q_in, q_mul;\n"
                "  assign m = a * b;\n"
                "  assign q_in = a ^ d;\n"
                "  assign q_mul = m ^ d;\n"
                "  function automatic logic f_dyn(input logic [31:0] x, z, input logic [4:0] idx);\n"
                "    logic [31:0] r;\n"
                "    r = x;\n"
                "    r ^= z;\n"
                "    return r[idx];\n"
                "  endfunction\n"
                "  function automatic logic f_idx(input logic [31:0] x, input logic [4:0] idx);\n"
                "    return x[idx];\n"
                "  endfunction\n"
                "  assign y_in = f_dyn(a, d, k);\n"
                "  assign y_in_ctrl = q_in[k];\n"
                "  assign y_mul = f_dyn(m, d, k);\n"
                "  assign y_mul_ctrl = q_mul[k];\n"
                "  assign y_w2 = f_idx(w[2], k);\n"
                "endmodule\n",
            )
            proc, data, _ = _run_lde_json([sv], "top", timeout_s=15)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y_in"]["comb_fo4"], 10.1, places=2)
            self.assertAlmostEqual(
                eps["top.y_in"]["comb_fo4"],
                eps["top.y_in_ctrl"]["comb_fo4"],
                places=2,
            )
            self.assertAlmostEqual(eps["top.y_mul"]["comb_fo4"], 30.1, places=2)
            self.assertAlmostEqual(
                eps["top.y_mul"]["comb_fo4"],
                eps["top.y_mul_ctrl"]["comb_fo4"],
                places=2,
            )
            self.assertAlmostEqual(eps["top.y_w2"]["comb_fo4"], 8.5, places=2)
            ops_w2 = [st.get("operator", "") for st in eps["top.y_w2"].get("stages") or []]
            self.assertTrue(any("DynSel 32:1" in op for op in ops_w2), ops_w2)

    def test_03_keep30c_local_field_and_element_writes(self):
        with tempfile.TemporaryDirectory(prefix="lde_r10_k30c_") as td:
            sv = _write_file(
                os.path.join(td, "k30c.sv"),
                "typedef struct packed { logic [31:0] p; logic [31:0] q; } s_t;\n"
                "module top(\n"
                "  input logic sel, input logic k,\n"
                "  input logic [31:0] a, b, d,\n"
                "  input s_t s0,\n"
                "  output logic [31:0] y_st, y_arr0, y_arr_loop, y_arr_dyn,\n"
                "  output logic [7:0] y_st_slice,\n"
                "  output logic [31:0] y_cmp_st, y_cmp_arr, y_clobber, y_cond_init,\n"
                "  output logic [31:0] y_sa_dyn\n"
                ");\n"
                "  logic [31:0] m;\n"
                "  assign m = a * b;\n"
                "  function automatic logic [31:0] f_st(input logic [31:0] x, z);\n"
                "    s_t r;\n"
                "    r.p = x;\n"
                "    r.q = z;\n"
                "    return r.p ^ r.q;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_arr0(input logic [31:0] x, z);\n"
                "    logic [31:0] c [2];\n"
                "    c[0] = x;\n"
                "    c[1] = z;\n"
                "    return c[0];\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_arr_loop(input logic [31:0] x, z);\n"
                "    logic [31:0] c [2];\n"
                "    for (int i = 0; i < 2; i++) c[i] = (i == 0) ? x : z;\n"
                "    return c[0] ^ c[1];\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_arr_dyn(input logic [31:0] x, z, input logic idx);\n"
                "    logic [31:0] c [2];\n"
                "    c[0] = x;\n"
                "    c[1] = z;\n"
                "    return c[idx];\n"
                "  endfunction\n"
                "  function automatic logic [7:0] f_st_slice(input logic [31:0] x, z);\n"
                "    s_t r;\n"
                "    r.p = x ^ z;\n"
                "    return r.p[15:8] ^ r.p[7:0];\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_cmp_st(input logic [31:0] x, z);\n"
                "    s_t r;\n"
                "    r.p = x;\n"
                "    r.p ^= z;\n"
                "    return r.p;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_cmp_arr(input logic [31:0] x, z);\n"
                "    logic [31:0] c [2];\n"
                "    c[0] = x;\n"
                "    c[0] ^= z;\n"
                "    return c[0];\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_clobber(input logic [31:0] x, z);\n"
                "    s_t r;\n"
                "    r.p = x;\n"
                "    r = '{p: z, q: z};\n"
                "    return r.p;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_cond_init(input s_t base, input logic en, input logic [31:0] z);\n"
                "    s_t r;\n"
                "    r = base;\n"
                "    if (en) r.p = z;\n"
                "    return r.p;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_sa_dyn(input logic [31:0] x, z, input logic idx);\n"
                "    s_t arr [2];\n"
                "    arr[0].p = x;\n"
                "    arr[1].p = z;\n"
                "    return arr[idx].p;\n"
                "  endfunction\n"
                "  assign y_st = f_st(m, d);\n"
                "  assign y_arr0 = f_arr0(m, d);\n"
                "  assign y_arr_loop = f_arr_loop(m, d);\n"
                "  assign y_arr_dyn = f_arr_dyn(m, d, k);\n"
                "  assign y_st_slice = f_st_slice(m, d);\n"
                "  assign y_cmp_st = f_cmp_st(m, d);\n"
                "  assign y_cmp_arr = f_cmp_arr(m, d);\n"
                "  assign y_clobber = f_clobber(m, d) ^ a;\n"
                "  assign y_cond_init = f_cond_init(s0, sel, d);\n"
                "  assign y_sa_dyn = f_sa_dyn(m, d, k);\n"
                "endmodule\n",
            )
            proc, data, _ = _run_lde_json([sv], "top", timeout_s=15)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y_st"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eps["top.y_arr0"]["comb_fo4"], 20.0, places=2)
            self.assertAlmostEqual(eps["top.y_arr_loop"]["comb_fo4"], 23.3, places=2)
            self.assertAlmostEqual(eps["top.y_arr_dyn"]["comb_fo4"], 21.7, places=2)
            ops_dyn = [st.get("operator", "") for st in eps["top.y_arr_dyn"].get("stages") or []]
            self.assertTrue(any("DynSel 2:1" in op for op in ops_dyn), ops_dyn)
            self.assertAlmostEqual(eps["top.y_st_slice"]["comb_fo4"], 23.2, places=2)
            self.assertAlmostEqual(eps["top.y_cmp_st"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eps["top.y_cmp_arr"]["comb_fo4"], 21.6, places=2)
            # Whole-struct overwrite must clear stale field r.p = m (1.6 vs 21.6).
            self.assertAlmostEqual(eps["top.y_clobber"]["comb_fo4"], 1.6, places=2)
            self.assertIn("top.y_cond_init", eps)
            self.assertAlmostEqual(eps["top.y_cond_init"]["comb_fo4"], 1.7, places=2)
            self.assertAlmostEqual(eps["top.y_sa_dyn"]["comb_fo4"], 21.7, places=2)

    def test_04_keep31_straightline_nested_calls_and_dag_cap(self):
        with tempfile.TemporaryDirectory(prefix="lde_r10_k31_") as td:
            sv = _write_file(
                os.path.join(td, "k31_dag.sv"),
                "module top(input logic [31:0] a, d, input logic [11:0] di,\n"
                "           output logic [31:0] y_lfsr8, y_crc12, y_nest16);\n"
                "  function automatic logic [31:0] lfsr8(input logic [31:0] x);\n"
                "    logic [31:0] r;\n"
                "    r = x;\n"
                "    r = {r[30:0], r[31] ^ r[21] ^ r[1] ^ r[0]};\n"
                "    r = {r[30:0], r[31] ^ r[21] ^ r[1] ^ r[0]};\n"
                "    r = {r[30:0], r[31] ^ r[21] ^ r[1] ^ r[0]};\n"
                "    r = {r[30:0], r[31] ^ r[21] ^ r[1] ^ r[0]};\n"
                "    r = {r[30:0], r[31] ^ r[21] ^ r[1] ^ r[0]};\n"
                "    r = {r[30:0], r[31] ^ r[21] ^ r[1] ^ r[0]};\n"
                "    r = {r[30:0], r[31] ^ r[21] ^ r[1] ^ r[0]};\n"
                "    r = {r[30:0], r[31] ^ r[21] ^ r[1] ^ r[0]};\n"
                "    return r;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] st(input logic [31:0] c, input logic b);\n"
                "    return (c[0] ^ b) ? ((c >> 1) ^ 32'hEDB88320) : (c >> 1);\n"
                "  endfunction\n"
                "  function automatic logic [31:0] crc12(input logic [31:0] x, input logic [11:0] bits);\n"
                "    logic [31:0] c;\n"
                "    c = x;\n"
                "    c = st(c, bits[0]);  c = st(c, bits[1]);  c = st(c, bits[2]);  c = st(c, bits[3]);\n"
                "    c = st(c, bits[4]);  c = st(c, bits[5]);  c = st(c, bits[6]);  c = st(c, bits[7]);\n"
                "    c = st(c, bits[8]);  c = st(c, bits[9]);  c = st(c, bits[10]); c = st(c, bits[11]);\n"
                "    return c;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] xt(input logic [31:0] x, input logic [31:0] y);\n"
                "    return (x ^ y) + (x & y);\n"
                "  endfunction\n"
                "  assign y_lfsr8 = lfsr8(a);\n"
                "  assign y_crc12 = crc12(a ^ d, di);\n"
                "  assign y_nest16 = xt(xt(xt(xt(xt(xt(xt(xt(\n"
                "                    xt(xt(xt(xt(xt(xt(xt(xt(a, d), d), d), d), d), d), d), d),\n"
                "                    d), d), d), d), d), d), d), d);\n"
                "endmodule\n",
            )
            proc, data, elapsed = _run_lde_json([sv], "top", timeout_s=15)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertLess(elapsed, 5.0, elapsed)
            eps = _paths_by_ep(data)
            self.assertIn("top.y_lfsr8", eps)
            self.assertGreaterEqual(eps["top.y_lfsr8"]["comb_fo4"], 4.8)
            self.assertIn("top.y_crc12", eps)
            self.assertGreater(eps["top.y_crc12"]["comb_fo4"], 28.0)
            self.assertIn("top.y_nest16", eps)
            self.assertGreater(eps["top.y_nest16"]["comb_fo4"], 20.0)

            # Force shared-DAG depth > 384 to verify DAG-depth cap before DELAY_MAX_DEPTH=500.
            sv_cap = _write_file(
                os.path.join(td, "k31_dag_cap.sv"),
                "module top(input logic [31:0] a, d, output logic [31:0] y);\n"
                "  function automatic logic [31:0] big(input logic [31:0] x, z);\n"
                "    logic [31:0] r;\n"
                "    r = x;\n"
                "    for (int i = 0; i < 600; i++)\n"
                "      r = (r ^ z) + (r & (z + i)) + (r | (z ^ (i + 1))) + (r - (z ^ (i + 2)));\n"
                "    return r;\n"
                "  endfunction\n"
                "  assign y = big(a, d);\n"
                "endmodule\n",
            )
            pcap, dcap, ecap = _run_lde_json([sv_cap], "top", timeout_s=15)
            self.assertLess(ecap, 8.0, ecap)
            self.assertEqual(pcap.returncode, 0, (pcap.stdout, pcap.stderr))
            self.assertNotIn("[DEPTH-LIMIT]", pcap.stdout + pcap.stderr)
            eps_c = _paths_by_ep(dcap)
            self.assertIn("top.y", eps_c)
            self.assertGreater(eps_c["top.y"]["comb_fo4"], 50.0)

            # Deep re-convergent crc300 and skew250 must complete cleanly with SSA checkpointing.
            for dtag, dbody in (
                ("crc300", "for (int i=0;i<300;i++) r = r[0] ? ((r >> 1) ^ 32'hEDB88320) : (r >> 1);"),
                ("skew250", "for (int i=0;i<250;i++) r = r ^ (r & (r | z));"),
            ):
                svd = _write_file(
                    os.path.join(td, f"{dtag}.sv"),
                    f"module top(input logic [31:0] a, d, output logic [31:0] y);\n"
                    f"  function automatic logic [31:0] f(input logic [31:0] x, z);\n"
                    f"    logic [31:0] r; r = x; {dbody} return r;\n"
                    f"  endfunction\n"
                    f"  assign y = f(a, d);\n"
                    f"endmodule\n",
                )
                pd, dd, ed = _run_lde_json([svd], "top", timeout_s=15)
                self.assertLess(ed, 8.0, (dtag, ed))
                self.assertEqual(pd.returncode, 0, (dtag, pd.stdout, pd.stderr))
                self.assertNotIn("[DEPTH-LIMIT]", pd.stdout + pd.stderr, dtag)
                eps_d = _paths_by_ep(dd)
                self.assertIn("top.y", eps_d, dtag)
                self.assertGreater(eps_d["top.y"]["comb_fo4"], 50.0, dtag)

            # Force >32,768 unique DAG nodes with shallow depth to verify fn-inline-size cap=32768.
            sv_wide = _write_file(
                os.path.join(td, "k31_size_cap.sv"),
                "module top(input logic [31:0] a, d, output logic [31:0] y);\n"
                "  function automatic logic [31:0] wide(input logic [31:0] x, z);\n"
                "    logic [31:0] acc;\n"
                "    acc = x;\n"
                "    for (int i = 0; i < 600; i++)\n"
                "      acc = acc + ((x ^ (i + 1)) + (z & (i + 2)) + (x | (i + 3)) + (z ^ (i + 4)) +\n"
                "                   (x + (i + 5)) + (z - (i + 6)) + (x ^ (z + i)));\n"
                "    return acc;\n"
                "  endfunction\n"
                "  assign y = wide(a, d);\n"
                "endmodule\n",
            )
            pwide, dwide, ewide = _run_lde_json([sv_wide], "top", timeout_s=15)
            self.assertLess(ewide, 8.0, ewide)
            self.assertEqual(pwide.returncode, 0, (pwide.stdout, pwide.stderr))
            self.assertIn("kind=fn-inline-size", pwide.stdout)
            self.assertIn("cap=32768", pwide.stdout)
            self.assertIn("switching remaining loops to conservative single walk", pwide.stdout)
            eps_w = _paths_by_ep(dwide)
            self.assertIn("top.y", eps_w)
            self.assertGreater(eps_w["top.y"]["comb_fo4"], 30.0)

            # Re-convergent 30-step + and | DAGs plus small shared add DAG (s=a+a; t=s+s == 14.0).
            sv_reconv = _write_file(
                os.path.join(td, "k31_reconv.sv"),
                "module top(input logic [31:0] a, b, output logic [31:0] y_add, y_or, y_s4);\n"
                "  function automatic logic [31:0] f_add(input logic [31:0] x);\n"
                "    logic [31:0] r;\n"
                "    r = x;\n"
                "    for (int i = 0; i < 30; i++) r = r + r;\n"
                "    return r;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_or(input logic [31:0] x, z);\n"
                "    logic [31:0] r;\n"
                "    r = x;\n"
                "    for (int i = 0; i < 30; i++) r = (r | x) | (r | z);\n"
                "    return r;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_s4(input logic [31:0] x);\n"
                "    logic [31:0] s, t;\n"
                "    s = x + x;\n"
                "    t = s + s;\n"
                "    return t;\n"
                "  endfunction\n"
                "  assign y_add = f_add(a);\n"
                "  assign y_or = f_or(a, b);\n"
                "  assign y_s4 = f_s4(a);\n"
                "endmodule\n",
            )
            prec, drec, erec = _run_lde_json([sv_reconv], "top", timeout_s=15)
            self.assertLess(erec, 5.0, erec)
            self.assertEqual(prec.returncode, 0, prec.stderr)
            eps_r = _paths_by_ep(drec)
            self.assertIn("top.y_add", eps_r)
            self.assertNotIn("capped", eps_r["top.y_add"])
            self.assertLess(eps_r["top.y_add"]["comb_fo4"], 200.0)
            self.assertIn("top.y_or", eps_r)
            self.assertNotIn("capped", eps_r["top.y_or"])
            self.assertAlmostEqual(eps_r["top.y_s4"]["comb_fo4"], 14.0, places=2)
            ops_s4 = [st.get("operator", "") for st in eps_r["top.y_s4"].get("stages") or []]
            self.assertIn("CSA(2)+CPA 4-op", ops_s4)

    def test_05_keep32_uncapped_crc8_firsthit20_divergent_and_json_marker(self):
        with tempfile.TemporaryDirectory(prefix="lde_r10_k32_") as td:
            sv = _write_file(
                os.path.join(td, "k32.sv"),
                "module ch_crc #(parameter int N=8)(input logic [31:0] x, output logic [31:0] y);\n"
                "  function automatic logic [31:0] crc(input logic [31:0] v);\n"
                "    logic [31:0] c;\n"
                "    c = v;\n"
                "    for (int i = 0; i < N; i++)\n"
                "      c = c[0] ? ((c >> 1) ^ 32'hEDB88320) : (c >> 1);\n"
                "    return c;\n"
                "  endfunction\n"
                "  assign y = crc(x);\n"
                "endmodule\n"
                "module top(input logic [31:0] a, d, input logic [19:0] x20,\n"
                "           output logic [31:0] y_crc8, y_fh20, y_div);\n"
                "  function automatic logic [31:0] crc8(input logic [31:0] x);\n"
                "    logic [31:0] c;\n"
                "    c = x;\n"
                "    for (int i = 0; i < 8; i++)\n"
                "      c = c[0] ? ((c >> 1) ^ 32'hEDB88320) : (c >> 1);\n"
                "    return c;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] first_hit20(input logic [19:0] x);\n"
                "    logic [31:0] r;\n"
                "    r = '0;\n"
                "    for (int i = 0; i < 20; i++)\n"
                "      if (x[i] && !r[31]) r = {1'b1, 31'(i)};\n"
                "    return r;\n"
                "  endfunction\n"
                "  logic [31:0] v [4];\n"
                "  for (genvar g = 0; g < 4; g++) begin : G\n"
                "    ch_crc #(.N(g * 2 + 2)) u(.x(a ^ d), .y(v[g]));\n"
                "  end\n"
                "  assign y_crc8 = crc8(a ^ d);\n"
                "  assign y_fh20 = first_hit20(x20);\n"
                "  assign y_div = v[0] | v[1] | v[2] | v[3];\n"
                "endmodule\n",
            )
            proc, data, elapsed = _run_lde_json([sv], "top", timeout_s=15)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertLess(elapsed, 5.0, elapsed)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y_crc8"]["comb_fo4"], 28.0, places=2)
            self.assertNotIn("capped", eps["top.y_crc8"])
            self.assertGreaterEqual(eps["top.y_fh20"]["comb_fo4"], 36.0)
            self.assertNotIn("capped", eps["top.y_fh20"])
            self.assertAlmostEqual(eps["top.y_div"]["comb_fo4"], 30.0, places=2)
            self.assertNotIn("capped", eps["top.y_div"])

            # Divergent-bound parameter sweep (non-truncated _merge_fn_snapshots).
            sv_div = _write_file(
                os.path.join(td, "k32_div_outer.sv"),
                "module ch #(parameter int N=1)(input logic [31:0] a, d, output logic [31:0] y);\n"
                "  function automatic logic [31:0] f(input logic [31:0] x);\n"
                "    logic [31:0] c;\n"
                "    c = x;\n"
                "    for (int i = 0; i < N; i++)\n"
                "      c = c[0] ? ((c >> 1) ^ 32'hEDB88320) : (c >> 1);\n"
                "    return c;\n"
                "  endfunction\n"
                "  assign y = f(a ^ d);\n"
                "endmodule\n"
                "module top(input logic [31:0] a, d, output logic [31:0] y);\n"
                "  logic [31:0] w [5];\n"
                "  for (genvar g = 0; g < 5; g++) begin : G\n"
                "    ch #(.N(g + 4)) u(.a, .d, .y(w[g]));\n"
                "  end\n"
                "  assign y = w[0] | w[1] | w[2] | w[3] | w[4];\n"
                "endmodule\n",
            )
            pdiv, ddiv, _ = _run_lde_json([sv_div], "top", timeout_s=15)
            self.assertEqual(pdiv.returncode, 0, pdiv.stderr)
            eps_d = _paths_by_ep(ddiv)
            self.assertAlmostEqual(eps_d["top.y"]["comb_fo4"], 31.0, places=2)
            self.assertNotIn("capped", eps_d["top.y"])

            # Genuine divergent-bound outer for loop with an 8-step inner loop vs flat control.
            sv_outer = _write_file(
                os.path.join(td, "k32_outer_loop.sv"),
                "module ch_outer #(parameter int M=1)(\n"
                "  input logic [31:0] a, d,\n"
                "  input logic [31:0] v [4],\n"
                "  output logic [31:0] y\n"
                ");\n"
                "  function automatic logic [31:0] f_outer(input logic [31:0] x);\n"
                "    logic [31:0] acc;\n"
                "    acc = x;\n"
                "    for (int j = 0; j < M; j++) begin\n"
                "      logic [31:0] c;\n"
                "      c = acc ^ v[j];\n"
                "      for (int i = 0; i < 8; i++)\n"
                "        c = c[0] ? ((c >> 1) ^ 32'hEDB88320) : (c >> 1);\n"
                "      acc = c;\n"
                "    end\n"
                "    return acc;\n"
                "  endfunction\n"
                "  assign y = f_outer(a ^ d);\n"
                "endmodule\n"
                "module top(input logic [31:0] a, d, input logic [31:0] v [4],\n"
                "           output logic [31:0] y_div, y_ctrl);\n"
                "  logic [31:0] w [2];\n"
                "  ch_outer #(.M(1)) u1(.a, .d, .v, .y(w[0]));\n"
                "  ch_outer #(.M(2)) u2(.a, .d, .v, .y(w[1]));\n"
                "  assign y_div = w[0] | w[1];\n"
                "  function automatic logic [31:0] f_ctrl(input logic [31:0] x);\n"
                "    logic [31:0] c;\n"
                "    c = x ^ v[0];\n"
                "    for (int i = 0; i < 8; i++)\n"
                "      c = c[0] ? ((c >> 1) ^ 32'hEDB88320) : (c >> 1);\n"
                "    c = c ^ v[1];\n"
                "    for (int i = 0; i < 8; i++)\n"
                "      c = c[0] ? ((c >> 1) ^ 32'hEDB88320) : (c >> 1);\n"
                "    return c;\n"
                "  endfunction\n"
                "  assign y_ctrl = f_ctrl(a ^ d);\n"
                "endmodule\n",
            )
            pout, dout, eout = _run_lde_json([sv_outer], "top", timeout_s=15)
            self.assertEqual(pout.returncode, 0, pout.stderr)
            self.assertLess(eout, 8.0, eout)
            eps_o = _paths_by_ep(dout)
            self.assertNotIn("capped", eps_o["top.y_div"])
            self.assertNotIn("capped", eps_o["top.y_ctrl"])
            self.assertAlmostEqual(
                eps_o["top.y_div"]["comb_fo4"],
                eps_o["top.y_ctrl"]["comb_fo4"] + 1.0,
                places=2,
            )

    def test_06_determinism_modes_and_tier3_cache(self):
        with tempfile.TemporaryDirectory(prefix="lde_r10_det_") as td:
            src_tpl = (
                "typedef struct packed {{ logic [31:0] p; logic [31:0] q; }} s_t;\n"
                "module top(input logic [31:0] a, b, d, input logic [4:0] k,\n"
                "           output logic [7:0] y_xor, output logic y_dyn,\n"
                "           output logic [31:0] y_st, y_crc);\n"
                "  logic [31:0] m;\n"
                "  assign m = {M_EXPR};\n"
                "  function automatic logic [7:0] fx(input logic [31:0] x, z);\n"
                "    logic [31:0] r; r = x; r ^= z; return r[15:8] ^ r[7:0];\n"
                "  endfunction\n"
                "  function automatic logic fd(input logic [31:0] x, z, input logic [4:0] i);\n"
                "    logic [31:0] r; r = x; r ^= z; return r[i];\n"
                "  endfunction\n"
                "  function automatic logic [31:0] fs(input logic [31:0] x, z);\n"
                "    s_t r; r.p = x; r.q = z; return r.p ^ r.q;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] fc(input logic [31:0] x);\n"
                "    logic [31:0] c; c = x;\n"
                "    for (int i = 0; i < 8; i++)\n"
                "      c = c[0] ? ((c >> 1) ^ 32'hEDB88320) : (c >> 1);\n"
                "    return c;\n"
                "  endfunction\n"
                "  assign y_xor = fx(m, d);\n"
                "  assign y_dyn = fd(a, d, k);\n"
                "  assign y_st = fs(m, d);\n"
                "  assign y_crc = fc(a ^ d);\n"
                "endmodule\n"
            )
            sv = _write_file(os.path.join(td, "det_r10.sv"), src_tpl.format(M_EXPR="a * b"))
            p_ref, d_ref, _ = _run_lde_json([sv], "top", ("--workers", "1"), {"PYTHONHASHSEED": "0"})
            self.assertEqual(p_ref.returncode, 0, p_ref.stderr)
            ref = json.dumps(d_ref["paths"], sort_keys=True)
            for args, env_ex in (
                (("--workers", "2"), {"PYTHONHASHSEED": "1"}),
                (("--workers", "4"), {"PYTHONHASHSEED": "0"}),
                (("--workers", "1"), {"LDE_O1_MEMO": "0"}),
                (("--workers", "1"), {"LDE_O1_MEMO": "1"}),
                (("--workers", "1"), {"LDE_W27_AGREE": "1"}),
                (("--workers", "1"), {"LDE_W27_AGREE": "1", "LDE_M3_SHADOW": "1"}),
            ):
                p_r, d_r, _ = _run_lde_json([sv], "top", args, env_ex)
                self.assertEqual(p_r.returncode, 0, (args, env_ex, p_r.stderr))
                self.assertEqual(ref, json.dumps(d_r["paths"], sort_keys=True), (args, env_ex))
                if env_ex.get("LDE_M3_SHADOW") == "1":
                    self.assertNotIn("reconcile=MISMATCH", p_r.stdout)

            # Tier-3 cache invalidation check.
            cache_p = os.path.join(td, "r10.cache")
            pc1, dc1, _ = _run_lde_json([sv], "top", ("--cache", cache_p))
            self.assertEqual(pc1.returncode, 0, pc1.stderr)
            self.assertAlmostEqual(_paths_by_ep(dc1)["top.y_st"]["comb_fo4"], 21.6, places=2)
            _write_file(sv, src_tpl.format(M_EXPR="a ^ b"))
            pt3, dt3, _ = _run_lde_json([sv], "top", ("--cache", cache_p))
            pcold, dcold, _ = _run_lde_json([sv], "top", ("--no-cache",))
            self.assertEqual(pt3.returncode, 0, pt3.stderr)
            self.assertEqual(pcold.returncode, 0, pcold.stderr)
            self.assertAlmostEqual(_paths_by_ep(dt3)["top.y_st"]["comb_fo4"], 3.2, places=2)
            self.assertEqual(
                json.dumps(dt3["paths"], sort_keys=True),
                json.dumps(dcold["paths"], sort_keys=True),
            )

    def test_07_verifier_r1_keep_regressions(self):
        with tempfile.TemporaryDirectory(prefix="lde_r10_vr1_") as td:
            sv = _write_file(
                os.path.join(td, "vr1_keep.sv"),
                "typedef struct packed { logic [31:0] p; logic [31:0] q; } s_t;\n"
                "typedef struct packed { s_t sub; logic [31:0] extra; } outer_t;\n"
                "typedef struct packed { logic [31:0] p; logic flag; } flag_t;\n"
                "typedef struct packed { logic [7:0] p; logic [55:0] q; } asym_t;\n"
                "module top(input logic [31:0] a, b, d, input logic [1:0] ii, input logic jj,\n"
                "           input logic [2:0] idx, input flag_t fx, fz, input asym_t ax, az,\n"
                "           output logic y_flag, y_asym, y_bit0,\n"
                "           output logic [31:0] y_arr_ow, y_nest_ow, y_pw, y_sib, y_2d, y_sparse);\n"
                "  logic [31:0] m;\n"
                "  assign m = a * b;\n"
                "  function automatic logic f_flag(input flag_t x, z);\n"
                "    flag_t r; r = x ^ z; return !r.flag;\n"
                "  endfunction\n"
                "  function automatic logic f_asym(input asym_t x, z, input logic [2:0] s);\n"
                "    asym_t r; r = x ^ z; return r.p[s];\n"
                "  endfunction\n"
                "  function automatic logic f_bit0(input logic [31:0] x0, x1, x2, x3, input logic [1:0] s);\n"
                "    logic [31:0] c [4];\n"
                "    c[0] = x0; c[1] = x1; c[2] = x2; c[3] = x3;\n"
                "    return !c[s][0];\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_2d(input logic [31:0] x, z, input logic [1:0] i0, input logic i1);\n"
                "    logic [31:0] c [4][2];\n"
                "    for (int p = 0; p < 4; p++)\n"
                "      for (int q = 0; q < 2; q++) c[p][q] = (q == 0) ? x : z;\n"
                "    return c[i0][i1];\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_sparse(input logic [31:0] x, z, input logic s);\n"
                "    s_t arr [2];\n"
                "    arr[0].p = x;\n"
                "    arr[1].q = z;\n"
                "    return arr[s].p;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_arr_ow(input logic [31:0] x, z);\n"
                "    s_t arr [2];\n"
                "    arr[0].p = x;\n"
                "    arr[0] = '{p: z, q: z};\n"
                "    return arr[0].p;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_nest_ow(input logic [31:0] x, z);\n"
                "    outer_t o;\n"
                "    o.sub.p = x;\n"
                "    o.sub = '{p: z, q: z};\n"
                "    return o.sub.p;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_pw(input logic [31:0] x, z);\n"
                "    logic [31:0] c [2];\n"
                "    c[0] = x;\n"
                "    c[0][7:0] = z[7:0];\n"
                "    return c[0];\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_sib(input logic [31:0] x);\n"
                "    s_t r;\n"
                "    r.p = x;\n"
                "    return r.q;\n"
                "  endfunction\n"
                "  assign y_flag = f_flag(fx, fz);\n"
                "  assign y_asym = f_asym(ax, az, idx);\n"
                "  assign y_bit0 = f_bit0(a, b, d, a, ii);\n"
                "  assign y_2d = f_2d(a, d, ii, jj);\n"
                "  assign y_sparse = f_sparse(a, d, jj);\n"
                "  assign y_arr_ow = f_arr_ow(m, d) ^ a;\n"
                "  assign y_nest_ow = f_nest_ow(m, d) ^ a;\n"
                "  assign y_pw = f_pw(a, m);\n"
                "  assign y_sib = f_sib(m) ^ (d ^ a);\n"
                "endmodule\n",
            )
            proc, data, _ = _run_lde_json([sv], "top", timeout_s=15)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)
            self.assertAlmostEqual(eps["top.y_flag"]["comb_fo4"], 2.6, places=2)
            ops_flag = [st.get("operator", "") for st in eps["top.y_flag"].get("stages") or []]
            self.assertTrue(any("Unary LogNot" in op for op in ops_flag), ops_flag)
            self.assertAlmostEqual(eps["top.y_asym"]["comb_fo4"], 6.7, places=2)
            ops_asym = [st.get("operator", "") for st in eps["top.y_asym"].get("stages") or []]
            self.assertTrue(any("DynSel 8:1" in op for op in ops_asym), ops_asym)
            self.assertAlmostEqual(eps["top.y_bit0"]["comb_fo4"], 4.4, places=2)
            ops_bit0 = [st.get("operator", "") for st in eps["top.y_bit0"].get("stages") or []]
            self.assertTrue(any("Unary LogNot" in op for op in ops_bit0), ops_bit0)
            ops_2d = [st.get("operator", "") for st in eps["top.y_2d"].get("stages") or []]
            self.assertTrue(any("DynSel 8:1" in op for op in ops_2d), ops_2d)
            self.assertAlmostEqual(eps["top.y_2d"]["comb_fo4"], 6.8, places=2)
            ops_sp = [st.get("operator", "") for st in eps["top.y_sparse"].get("stages") or []]
            self.assertTrue(any("DynSel 2:1" in op for op in ops_sp), ops_sp)
            self.assertAlmostEqual(eps["top.y_sparse"]["comb_fo4"], 1.7, places=2)
            self.assertAlmostEqual(eps["top.y_arr_ow"]["comb_fo4"], 1.6, places=2)
            self.assertAlmostEqual(eps["top.y_nest_ow"]["comb_fo4"], 1.6, places=2)
            self.assertAlmostEqual(eps["top.y_pw"]["comb_fo4"], 20.0, places=2)
            # Uninitialized r.q carries __uninit_decl (not proven zero), so r.q ^ (d ^ a) = 3.2; still decoupled from r.p (20.0).
            self.assertAlmostEqual(eps["top.y_sib"]["comb_fo4"], 3.2, places=2)

        # Unit checks for KEEP-R10-1 (exact-depth truncated dag_memo) and KEEP-R10-5 (_W1_GENERATION bump).
        if SRC not in sys.path:
            sys.path.insert(0, SRC)
        import delay_calc
        import fo4_state

        def _id(nm):
            return {"kind": "IdentifierName", "identifier": {"kind": "Identifier", "text": nm}}

        def _lit(val):
            return {"kind": "IntegerLiteralExpression", "literal": {"kind": "IntegerLiteral", "text": str(val)}}

        def _bin(kind, op, l, r):
            return {"kind": kind, "operatorToken": {"kind": "Op", "text": op}, "left": l, "right": r}

        saved_d = fo4_state._DELAY_MAX_DEPTH
        saved_svcs = (
            delay_calc._is_parameter_name,
            delay_calc.get_bit_width_from_elaborator,
            delay_calc._lazy_splice_for,
            delay_calc._inst_params_svc,
        )
        try:
            fo4_state.reset_global_state()
            fo4_state._DELAY_MAX_DEPTH = 40
            delay_calc.set_elab_services(
                lambda *a, **k: False,
                lambda em, nm: 1 if nm in ("top.b", "b") else 32,
                lambda *a, **k: None,
            )
            small_taut = _bin(
                "LogicalOrExpression", "||",
                _bin("EqualityExpression", "==", _id("top.b"), _lit(0)),
                _bin("EqualityExpression", "==", _id("top.b"), _lit(1)),
            )
            deep50 = _id("top.a")
            for _ in range(50):
                deep50 = _bin("BinaryXorExpression", "^", deep50, _id("top.c"))
            taut_or = _bin("LogicalOrExpression", "||", {"kind": "ParenthesizedExpression", "expression": small_taut}, deep50)
            root_x = _bin("BinaryXorExpression", "^", _id("top.a"), taut_or)
            sigs = {"top.a": None, "top.b": None, "top.c": None}

            def _eval_at(node, d, ctx):
                fo4_state._TAINT_STACK.append([set(), set(), False, 0])
                try:
                    rv = delay_calc.calculate_tree_delay(node, ctx, _depth=d)
                    return rv[0], fo4_state._TAINT_STACK[-1][2]
                finally:
                    fo4_state._TAINT_STACK.pop()

            ctx_clean = delay_calc.RunCtx(sigs, {}, delay_calc.DepSet(), set(), {})
            d_clean, tr_clean = _eval_at(root_x, 2, ctx_clean)
            ctx_t = delay_calc.RunCtx(sigs, {}, delay_calc.DepSet(), set(), {})
            _eval_at(root_x, 41, ctx_t)
            d_shallow, tr_shallow = _eval_at(root_x, 2, ctx_t)
            self.assertAlmostEqual(d_shallow, 1.6, places=2)
            self.assertAlmostEqual(d_shallow, d_clean, places=2)
            self.assertEqual(tr_shallow, tr_clean)

            ctx_s = delay_calc.RunCtx(sigs, {}, delay_calc.DepSet(), set(), {})
            _eval_at(small_taut, 41, ctx_s)
            d_st, tr_st = _eval_at(small_taut, 39, ctx_s)
            self.assertAlmostEqual(d_st, 0.0, places=2)
            self.assertFalse(tr_st)

            fo4_state._DELAY_MAX_DEPTH = 20
            alt_sigs = {f"top.s{i}": None for i in range(12)}
            alt10 = _id("top.s0")
            for i in range(10):
                if i % 2 == 0:
                    alt10 = _bin("BinaryAndExpression", "&", alt10, _id(f"top.s{i + 1}"))
                else:
                    alt10 = _bin("BinaryOrExpression", "|", alt10, _id(f"top.s{i + 1}"))
            ctx_d15 = delay_calc.RunCtx(alt_sigs, {}, delay_calc.DepSet(), set(), {})
            d15, tr15 = _eval_at(alt10, 15, ctx_d15)
            d19_memo, tr19_memo = _eval_at(alt10, 19, ctx_d15)
            ctx_d19 = delay_calc.RunCtx(alt_sigs, {}, delay_calc.DepSet(), set(), {})
            d19_clean, tr19_clean = _eval_at(alt10, 19, ctx_d19)
            self.assertAlmostEqual(d15, 6.0, places=2)
            self.assertTrue(tr15)
            self.assertAlmostEqual(d19_memo, 2.0, places=2)
            self.assertAlmostEqual(d19_memo, d19_clean, places=2)
            self.assertEqual(tr19_memo, tr19_clean)

            # KEEP-R10-5: mid-call _W1_GENERATION bump must not store stale 0 under new generation.
            fo4_state.reset_global_state()
            sig_a = _id("top.sa")
            sig_b = _id("top.sb")
            cond_n = {"kind": "ConditionalExpression", "predicate": _id("top.sel"), "left": sig_a, "right": sig_b}

            def _mock_bw(em, nm):
                if nm == "top.sa":
                    return 32 if fo4_state._W1_GENERATION[0] >= 1 else 0
                if nm == "top.sb" and fo4_state._W1_GENERATION[0] == 0:
                    fo4_state._W1_GENERATION[0] = 1
                return 0

            delay_calc.set_elab_services(lambda *a, **k: False, _mock_bw, lambda *a, **k: None)
            em_dummy = {"top": object()}
            w1 = delay_calc._node_width(cond_n, {}, em_dummy)
            self.assertEqual(w1, 1)
            self.assertFalse(any(k[2] == 1 for k in fo4_state._NODE_PROBE_CACHE))
            self.assertNotIn((id(cond_n), id(em_dummy), 0), fo4_state._NODE_PROBE_CACHE)
            fo4_state._NODE_WIDTH_CACHE.clear()
            w2 = delay_calc._node_width(cond_n, {}, em_dummy)
            self.assertEqual(w2, 32)
            self.assertEqual(fo4_state._NODE_PROBE_CACHE[(id(cond_n), id(em_dummy), 1)][2], 32)
            self.assertEqual(fo4_state._NODE_PROBE_CACHE[(id(sig_a), id(em_dummy), 1)][2], 32)
        finally:
            fo4_state._DELAY_MAX_DEPTH = saved_d
            delay_calc.set_elab_services(*saved_svcs)

    def test_08_verifier_r2_keep_regressions(self):
        with tempfile.TemporaryDirectory(prefix="lde_r10_vr2_") as td:
            sv = _write_file(
                os.path.join(td, "vr2.sv"),
                "typedef struct packed { logic [31:0] p; logic [31:0] q; } s_t;\n"
                "typedef struct packed { s_t sub; logic [31:0] extra; } outer_t;\n"
                "typedef struct packed { logic [31:0] p; logic flag; } flag_t;\n"
                "typedef struct packed { logic [7:0] p; logic [55:0] q; } asym_t;\n"
                "module top(\n"
                "  input  logic [31:0] a, b, d,\n"
                "  input  logic        s, en, s1, s2,\n"
                "  input  logic [1:0]  ii,\n"
                "  input  logic [4:0]  bi,\n"
                "  input  logic [5:0]  idx,\n"
                "  input  flag_t       fx, fz,\n"
                "  input  asym_t       ax, az,\n"
                "  output logic        y_tmp_bi, y_sa_nb, y_not_b0, y_not_s4, y_and_s4, y_tmp_b0,\n"
                "  output logic [31:0] y_arr_mix_mul, y_arr_mix_decoupled, y_arr_ow_p, y_arr_ow_q,\n"
                "  output logic [31:0] y_nest_sib, y_nest_arr_sib, y_nest_arr_hit,\n"
                "  output logic        y_par_c0, y_par_flag, y_par_redp,\n"
                "  output logic        y_cond_asym,\n"
                "  output logic [31:0] y_ret_field, y_ret_elem_p, y_ret_elem_q, y_ret_elem_ow_q,\n"
                "  output logic [31:0] y_dyn_cap, y_diff_mux\n"
                ");\n"
                "  logic [31:0] m;\n"
                "  assign m = a * b;\n"
                "  function automatic logic f_tmp_bi(input logic [31:0] x, z, input logic sel, input logic [4:0] bsel);\n"
                "    s_t arr [2]; s_t tmp;\n"
                "    arr[0].p = x; arr[1].p = z; tmp = arr[sel]; return tmp.p[bsel];\n"
                "  endfunction\n"
                "  function automatic logic f_sa_nb(input logic [31:0] x, z, input logic sel, input logic [4:0] bsel);\n"
                "    s_t arr [2];\n"
                "    arr[0].p = x; arr[1].p = z; return arr[sel].p[bsel];\n"
                "  endfunction\n"
                "  function automatic logic f_not_b0(input logic [31:0] x, z, input logic sel);\n"
                "    s_t arr [2];\n"
                "    arr[0].p = x; arr[1].p = z; return !arr[sel].p[0];\n"
                "  endfunction\n"
                "  function automatic logic f_not_s4(input logic [31:0] x, z, input logic sel);\n"
                "    s_t arr [2];\n"
                "    arr[0].p = x; arr[1].p = z; return !arr[sel].p[3:0];\n"
                "  endfunction\n"
                "  function automatic logic f_and_s4(input logic [31:0] x, z, input logic sel);\n"
                "    s_t arr [2];\n"
                "    arr[0].p = x; arr[1].p = z; return &(arr[sel].p[3:0]);\n"
                "  endfunction\n"
                "  function automatic logic f_tmp_b0(input logic [31:0] x, z, input logic sel);\n"
                "    logic [31:0] c [2]; logic [31:0] tmp;\n"
                "    c[0] = x; c[1] = z; tmp = c[sel]; return !tmp[0];\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_arr_mix_mul(input logic [31:0] x, mm, input logic sel);\n"
                "    s_t arr [2];\n"
                "    arr[0].p = x; arr[1] = '{p: mm, q: x}; return arr[sel].p;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_arr_mix_decoupled(input logic [31:0] x, mm, input logic sel);\n"
                "    s_t arr [2];\n"
                "    arr[0].p = x; arr[1] = '{p: x, q: mm}; return arr[sel].p;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_arr_ow_p(input logic [31:0] x, mm, z, input logic sel);\n"
                "    s_t arr [2];\n"
                "    arr[0].p = mm; arr[0] = '{p: x, q: mm}; arr[1].p = z; return arr[sel].p;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_arr_ow_q(input logic [31:0] x, mm, z, input logic sel);\n"
                "    s_t arr [2];\n"
                "    arr[0].p = mm; arr[0] = '{p: x, q: mm}; arr[1].q = z; return arr[sel].q;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_nest_sib(input logic [31:0] mm);\n"
                "    outer_t o; o.sub.p = mm; return o.sub.q;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_nest_arr_sib(input logic [31:0] mm);\n"
                "    s_t arr [2]; arr[0].p = mm; return arr[0].q;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_nest_arr_hit(input logic [31:0] mm, z, input logic sel);\n"
                "    outer_t arr [2];\n"
                "    arr[0].sub.p = z; arr[1].sub = '{p: mm, q: z}; return arr[sel].sub.p;\n"
                "  endfunction\n"
                "  function automatic logic f_par_c0(input logic [31:0] x0, x1, x2, input logic [1:0] sel);\n"
                "    logic [31:0] c [4];\n"
                "    c[0] = x0; c[1] = x1; c[2] = x2; c[3] = x0; return !(c[sel][0]);\n"
                "  endfunction\n"
                "  function automatic logic f_par_flag(input flag_t x, z);\n"
                "    flag_t r; r = x ^ z; return !(r.flag);\n"
                "  endfunction\n"
                "  function automatic logic f_par_redp(input flag_t x, z);\n"
                "    flag_t r; r = x ^ z; return &(r.p);\n"
                "  endfunction\n"
                "  function automatic logic f_cond_asym(input logic sel, input asym_t x, z, input logic [5:0] k);\n"
                "    asym_t r; r = sel ? x : z; return r.p[k];\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_ret_field(input logic [31:0] mm);\n"
                "    s_t c [2]; c[0].p = mm; return c[0];\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_ret_elem_p(input logic [31:0] mm);\n"
                "    s_t c [2]; s_t tmp; c[0].p = mm; tmp = c[0]; return tmp.p;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_ret_elem_q(input logic [31:0] mm);\n"
                "    s_t c [2]; s_t tmp; c[0].p = mm; tmp = c[0]; return tmp.q;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_ret_elem_ow_q(input logic [31:0] mm, z);\n"
                "    s_t c [2]; s_t tmp; c[0].p = mm; c[0].q = z; tmp = c[0]; return tmp.q;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_dyn_cap(input logic [31:0] x, mm, input logic i1, i2);\n"
                "    logic [31:0] c [2]; c[0] = x; c[1] = x; c[i1] = mm; return c[i2];\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_diff_mux(input logic [31:0] x, mm, input logic i1);\n"
                "    logic [31:0] a2 [2]; logic [31:0] a4 [4];\n"
                "    a2[0] = mm; a2[1] = x; a4[0] = mm; a4[1] = x; a4[2] = x; a4[3] = x;\n"
                "    return a2[i1] ^ a4[i1];\n"
                "  endfunction\n"
                "  assign y_tmp_bi = f_tmp_bi(a, d, s, bi);\n"
                "  assign y_sa_nb = f_sa_nb(a, d, s, bi);\n"
                "  assign y_not_b0 = f_not_b0(a, d, s);\n"
                "  assign y_not_s4 = f_not_s4(a, d, s);\n"
                "  assign y_and_s4 = f_and_s4(a, d, s);\n"
                "  assign y_tmp_b0 = f_tmp_b0(a, d, s);\n"
                "  assign y_arr_mix_mul = f_arr_mix_mul(a, m, s);\n"
                "  assign y_arr_mix_decoupled = f_arr_mix_decoupled(a, m, s);\n"
                "  assign y_arr_ow_p = f_arr_ow_p(a, m, d, s);\n"
                "  assign y_arr_ow_q = f_arr_ow_q(a, m, d, s);\n"
                "  assign y_nest_sib = f_nest_sib(m) ^ (a ^ d);\n"
                "  assign y_nest_arr_sib = f_nest_arr_sib(m) ^ (a ^ d);\n"
                "  assign y_nest_arr_hit = f_nest_arr_hit(m, d, s);\n"
                "  assign y_par_c0 = f_par_c0(a, b, d, ii);\n"
                "  assign y_par_flag = f_par_flag(fx, fz);\n"
                "  assign y_par_redp = f_par_redp(fx, fz);\n"
                "  assign y_cond_asym = f_cond_asym(en, ax, az, idx);\n"
                "  assign y_ret_field = f_ret_field(m);\n"
                "  assign y_ret_elem_p = f_ret_elem_p(m);\n"
                "  assign y_ret_elem_q = f_ret_elem_q(m) ^ (a ^ d);\n"
                "  assign y_ret_elem_ow_q = f_ret_elem_ow_q(m, d) ^ a;\n"
                "  assign y_dyn_cap = f_dyn_cap(a, m, s1, s2);\n"
                "  assign y_diff_mux = f_diff_mux(a, m, s1);\n"
                "endmodule\n",
            )
            proc, data, _ = _run_lde_json([sv], "top", timeout_s=20)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)

            def _ops(ep):
                return [st.get("operator", "") for st in eps[ep].get("stages") or []]

            self.assertAlmostEqual(eps["top.y_tmp_bi"]["comb_fo4"], 10.2, places=2)
            self.assertAlmostEqual(eps["top.y_sa_nb"]["comb_fo4"], 10.2, places=2)
            self.assertAlmostEqual(eps["top.y_not_b0"]["comb_fo4"], 2.7, places=2)
            self.assertTrue(any("Unary LogNot" in op for op in _ops("top.y_not_b0")), _ops("top.y_not_b0"))
            self.assertAlmostEqual(eps["top.y_not_s4"]["comb_fo4"], 4.7, places=2)
            self.assertTrue(any("Reduction LogNot" in op for op in _ops("top.y_not_s4")), _ops("top.y_not_s4"))
            self.assertAlmostEqual(eps["top.y_and_s4"]["comb_fo4"], 4.7, places=2)
            self.assertTrue(any("Reduction And" in op for op in _ops("top.y_and_s4")), _ops("top.y_and_s4"))
            self.assertAlmostEqual(eps["top.y_tmp_b0"]["comb_fo4"], 2.7, places=2)
            self.assertTrue(any("Unary LogNot" in op for op in _ops("top.y_tmp_b0")), _ops("top.y_tmp_b0"))

            self.assertAlmostEqual(eps["top.y_arr_mix_mul"]["comb_fo4"], 21.7, places=2)
            self.assertAlmostEqual(eps["top.y_arr_mix_decoupled"]["comb_fo4"], 1.7, places=2)
            self.assertAlmostEqual(eps["top.y_arr_ow_p"]["comb_fo4"], 1.7, places=2)
            self.assertAlmostEqual(eps["top.y_arr_ow_q"]["comb_fo4"], 21.7, places=2)

            # Uninitialized o.sub.q carries __uninit_decl (not proven zero), so o.sub.q ^ (a ^ d) = 3.2; still decoupled from o.sub.p (20.0).
            self.assertAlmostEqual(eps["top.y_nest_sib"]["comb_fo4"], 3.2, places=2)
            # Uninitialized arr[0].q carries __uninit_decl (not proven zero), so arr[0].q ^ (a ^ d) = 3.2; still decoupled from arr[0].p (20.0).
            self.assertAlmostEqual(eps["top.y_nest_arr_sib"]["comb_fo4"], 3.2, places=2)
            self.assertAlmostEqual(eps["top.y_nest_arr_hit"]["comb_fo4"], 21.7, places=2)

            self.assertAlmostEqual(eps["top.y_par_c0"]["comb_fo4"], 4.4, places=2)
            self.assertTrue(any("Unary LogNot" in op for op in _ops("top.y_par_c0")), _ops("top.y_par_c0"))
            self.assertAlmostEqual(eps["top.y_par_flag"]["comb_fo4"], 2.6, places=2)
            self.assertTrue(any("Unary LogNot" in op for op in _ops("top.y_par_flag")), _ops("top.y_par_flag"))
            self.assertAlmostEqual(eps["top.y_par_redp"]["comb_fo4"], 9.1, places=2)
            self.assertTrue(any("Reduction And" in op for op in _ops("top.y_par_redp")), _ops("top.y_par_redp"))

            self.assertAlmostEqual(eps["top.y_cond_asym"]["comb_fo4"], 6.8, places=2)
            self.assertTrue(any("DynSel 8:1" in op for op in _ops("top.y_cond_asym")), _ops("top.y_cond_asym"))

            self.assertAlmostEqual(eps["top.y_ret_field"]["comb_fo4"], 20.0, places=2)
            self.assertAlmostEqual(eps["top.y_ret_elem_p"]["comb_fo4"], 20.0, places=2)
            self.assertAlmostEqual(eps["top.y_ret_elem_q"]["comb_fo4"], 1.6, places=2)
            self.assertAlmostEqual(eps["top.y_ret_elem_ow_q"]["comb_fo4"], 1.6, places=2)

            self.assertAlmostEqual(eps["top.y_dyn_cap"]["comb_fo4"], 21.7, places=2)
            self.assertTrue(any("DynSel 2:1" in op for op in _ops("top.y_dyn_cap")), _ops("top.y_dyn_cap"))
            self.assertIn("top.y_diff_mux", eps)
            self.assertAlmostEqual(eps["top.y_diff_mux"]["comb_fo4"], 25.0, places=2)

    def test_09_verifier_r3_keep_regressions(self):
        with tempfile.TemporaryDirectory(prefix="lde_r10_vr3_") as td:
            sv = _write_file(
                os.path.join(td, "vr3.sv"),
                "typedef struct packed { logic [31:0] p; logic [31:0] q; } s_t;\n"
                "typedef struct packed { s_t sub; logic [31:0] extra; } outer_t;\n"
                "typedef struct packed { s_t inner; logic [31:0] pad; } mid_t;\n"
                "typedef struct packed { mid_t m; logic [31:0] top_pad; } deep_t;\n"
                "typedef struct { logic [31:0] arr [2]; logic [31:0] other; } arr_st_t;\n"
                "module top(\n"
                "  input  logic [31:0] a, b, d,\n"
                "  input  logic        s1, s2,\n"
                "  input  logic [1:0]  ii,\n"
                "  output logic        y_not_c4, y_not_c8, y_or_c4, y_and_c8,\n"
                "  output logic        y_not_2d4, y_not_oarr4,\n"
                "  output logic [31:0] y_sh2_p, y_sh2_q, y_sh3_p\n"
                ");\n"
                "  logic [31:0] m;\n"
                "  assign m = a * b;\n"
                "  function automatic logic f_not_c4(input logic [31:0] x, z, input logic [1:0] sel);\n"
                "    logic [31:0] c [4]; c[0] = x; c[1] = z; c[2] = x; c[3] = z; return !(c[sel][3:0]);\n"
                "  endfunction\n"
                "  function automatic logic f_not_c8(input logic [31:0] x, z, input logic [1:0] sel);\n"
                "    logic [31:0] c [4]; c[0] = x; c[1] = z; c[2] = x; c[3] = z; return !(c[sel][7:0]);\n"
                "  endfunction\n"
                "  function automatic logic f_or_c4(input logic [31:0] x, z, input logic [1:0] sel);\n"
                "    logic [31:0] c [4]; c[0] = x; c[1] = z; c[2] = x; c[3] = z; return |(c[sel][3:0]);\n"
                "  endfunction\n"
                "  function automatic logic f_and_c8(input logic [31:0] x, z, input logic [1:0] sel);\n"
                "    logic [31:0] c [4]; c[0] = x; c[1] = z; c[2] = x; c[3] = z; return &(c[sel][7:0]);\n"
                "  endfunction\n"
                "  function automatic logic f_not_2d4(input logic [31:0] x, z, input logic i0, i1);\n"
                "    logic [31:0] c2d [2][2];\n"
                "    c2d[0][0] = x; c2d[0][1] = z; c2d[1][0] = x; c2d[1][1] = z;\n"
                "    return !(c2d[i0][i1][3:0]);\n"
                "  endfunction\n"
                "  function automatic logic f_not_oarr4(input logic [31:0] x, z, input logic sel);\n"
                "    arr_st_t o; o.arr[0] = x; o.arr[1] = z; return !(o.arr[sel][3:0]);\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_sh2_p(input logic [31:0] x, z, mm, input logic sel);\n"
                "    outer_t arr [2];\n"
                "    arr[0] = '{sub: '{p: mm, q: x}, extra: z};\n"
                "    arr[0].sub = '{p: x, q: z};\n"
                "    arr[1].sub.p = z;\n"
                "    return arr[sel].sub.p;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_sh2_q(input logic [31:0] x, z, mm, input logic sel);\n"
                "    outer_t arr [2];\n"
                "    arr[0] = '{sub: '{p: mm, q: x}, extra: z};\n"
                "    arr[0].sub = '{p: x, q: z};\n"
                "    arr[1].sub.q = z;\n"
                "    return arr[sel].sub.q;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_sh3_p(input logic [31:0] x, z, mm, input logic sel);\n"
                "    deep_t arr [2];\n"
                "    arr[0].m = '{inner: '{p: mm, q: z}, pad: x};\n"
                "    arr[0].m.inner = '{p: x, q: z};\n"
                "    arr[1].m.inner.p = z;\n"
                "    return arr[sel].m.inner.p;\n"
                "  endfunction\n"
                "  assign y_not_c4 = f_not_c4(a, d, ii);\n"
                "  assign y_not_c8 = f_not_c8(a, d, ii);\n"
                "  assign y_or_c4 = f_or_c4(a, d, ii);\n"
                "  assign y_and_c8 = f_and_c8(a, d, ii);\n"
                "  assign y_not_2d4 = f_not_2d4(a, d, s1, s2);\n"
                "  assign y_not_oarr4 = f_not_oarr4(a, d, s1);\n"
                "  assign y_sh2_p = f_sh2_p(a, d, m, s1);\n"
                "  assign y_sh2_q = f_sh2_q(a, d, m, s1) ^ a;\n"
                "  assign y_sh3_p = f_sh3_p(a, d, m, s1) ^ a;\n"
                "endmodule\n",
            )
            proc, data, _ = _run_lde_json([sv], "top", timeout_s=20)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            eps = _paths_by_ep(data)

            def _ops(ep):
                return [st.get("operator", "") for st in eps[ep].get("stages") or []]

            self.assertAlmostEqual(eps["top.y_not_c4"]["comb_fo4"], 6.4, places=2)
            self.assertTrue(any("DynSel 4:1" in op for op in _ops("top.y_not_c4")), _ops("top.y_not_c4"))
            self.assertTrue(any("Reduction LogNot" in op for op in _ops("top.y_not_c4")), _ops("top.y_not_c4"))
            self.assertAlmostEqual(eps["top.y_not_c8"]["comb_fo4"], 7.9, places=2)
            self.assertTrue(any("DynSel 4:1" in op for op in _ops("top.y_not_c8")), _ops("top.y_not_c8"))
            self.assertTrue(any("Reduction LogNot" in op for op in _ops("top.y_not_c8")), _ops("top.y_not_c8"))
            self.assertAlmostEqual(eps["top.y_or_c4"]["comb_fo4"], 6.4, places=2)
            self.assertTrue(any("DynSel 4:1" in op for op in _ops("top.y_or_c4")), _ops("top.y_or_c4"))
            self.assertTrue(any("Reduction Or" in op for op in _ops("top.y_or_c4")), _ops("top.y_or_c4"))
            self.assertAlmostEqual(eps["top.y_and_c8"]["comb_fo4"], 7.9, places=2)
            self.assertTrue(any("DynSel 4:1" in op for op in _ops("top.y_and_c8")), _ops("top.y_and_c8"))
            self.assertTrue(any("Reduction And" in op for op in _ops("top.y_and_c8")), _ops("top.y_and_c8"))
            self.assertAlmostEqual(eps["top.y_not_2d4"]["comb_fo4"], 6.4, places=2)
            self.assertTrue(any("DynSel 4:1" in op for op in _ops("top.y_not_2d4")), _ops("top.y_not_2d4"))
            self.assertTrue(any("Reduction LogNot" in op for op in _ops("top.y_not_2d4")), _ops("top.y_not_2d4"))
            self.assertAlmostEqual(eps["top.y_not_oarr4"]["comb_fo4"], 4.7, places=2)
            self.assertTrue(any("DynSel 2:1" in op for op in _ops("top.y_not_oarr4")), _ops("top.y_not_oarr4"))
            self.assertTrue(any("Reduction LogNot" in op for op in _ops("top.y_not_oarr4")), _ops("top.y_not_oarr4"))

            self.assertAlmostEqual(eps["top.y_sh2_p"]["comb_fo4"], 1.7, places=2)
            self.assertTrue(any("DynSel 2:1" in op for op in _ops("top.y_sh2_p")), _ops("top.y_sh2_p"))
            self.assertAlmostEqual(eps["top.y_sh2_q"]["comb_fo4"], 3.3, places=2)
            self.assertAlmostEqual(eps["top.y_sh3_p"]["comb_fo4"], 3.3, places=2)

    def test_10_addendum_keep33_keep34_and_ruling1(self):
        with tempfile.TemporaryDirectory(prefix="lde_r10_add_") as td:
            # 1. KEEP-33 cases.
            sv33 = _write_file(
                os.path.join(td, "k33.sv"),
                "typedef struct packed { logic [31:0] f; logic [31:0] g; } s_t;\n"
                "module ch_rng #(parameter int N=1)(input logic [31:0] a, b, d, output logic [31:0] y);\n"
                "  logic [31:0] u [4]; logic [31:0] t [4];\n"
                "  for (genvar g=0;g<4;g++) begin : L assign u[g]=a*b; end\n"
                "  always_comb begin\n"
                "    t[2:3]=u[2:3];\n"
                "    for (int i=0;i<N;i++) t[i][7:0]=d[7:0];\n"
                "  end\n"
                "  assign y=t[3]^a;\n"
                "endmodule\n"
                "module top #(parameter int Q=2)(\n"
                "  input  logic [31:0] a, b, d,\n"
                "  output logic [31:0] y_a, y_rng0, y_rng1, y_rng_all,\n"
                "  output logic        y_a_sub, y_a_disj,\n"
                "  output logic [63:0] y_struct\n"
                ");\n"
                "  logic [31:0] t [4];\n"
                "  s_t q [4];\n"
                "  logic [31:0] u2 [4]; logic [31:0] t2 [4];\n"
                "  for (genvar g=0;g<4;g++) begin : L2 assign u2[g]=a*b; end\n"
                "  always_comb begin\n"
                "    t[0]=d; t[1]=d; t[2]=d; t[3]=d;\n"
                "    t[2][7:0]=(a*b)>>1;\n"
                "    q[0]={d,d}; q[1]={d,d}; q[2]={d,d}; q[3]={d,d};\n"
                "    q[2].f = a*b;\n"
                "    t2[2:3]=u2[2:3];\n"
                "    for (int i=0;i<4;i++) t2[i][7:0]=d[7:0];\n"
                "  end\n"
                "  ch_rng #(.N(1)) ur0(.a, .b, .d, .y(y_rng0));\n"
                "  ch_rng #(.N(4)) ur1(.a, .b, .d, .y(y_rng1));\n"
                "  assign y_a = t[Q] ^ a;\n"
                "  assign y_a_sub = t[Q][5] ^ a[0];\n"
                "  assign y_a_disj = t[Q][15] ^ a[0];\n"
                "  assign y_struct = q[Q] ^ {a, a};\n"
                "  assign y_rng_all = t2[3] ^ a;\n"
                "endmodule\n",
            )
            p33, d33, _ = _run_lde_json([sv33], "top", timeout_s=20)
            self.assertEqual(p33.returncode, 0, p33.stderr)
            e33 = _paths_by_ep(d33)
            self.assertAlmostEqual(e33["top.y_a"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(e33["top.y_a_sub"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(e33["top.y_a_disj"]["comb_fo4"], 1.6, places=2)
            self.assertAlmostEqual(e33["top.y_struct"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(e33["top.y_rng0"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(e33["top.y_rng1"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(e33["top.y_rng_all"]["comb_fo4"], 21.6, places=2)

            # 2. KEEP-34 cases.
            sv34 = _write_file(
                os.path.join(td, "k34.sv"),
                "module ch_d #(parameter int N=1)(\n"
                "  input logic en, input logic [15:0] a, b, input logic [31:0] d,\n"
                "  output logic y, output logic y_disj\n"
                ");\n"
                "  logic [31:0] m;\n"
                "  always_comb begin\n"
                "    m[31:16] = a * b;\n"
                "    for (int i=0; i<8*N; i++) if (en) m[i] = d[i];\n"
                "  end\n"
                "  assign y = m[31] ^ a[0];\n"
                "  assign y_disj = m[7] ^ a[0];\n"
                "endmodule\n"
                "module top(\n"
                "  input logic en, input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y_a, y_c,\n"
                "  output logic y_b, y_d0, y_d0_disj, y_d1, y_d1_disj\n"
                ");\n"
                "  logic [31:0] u [4]; logic [31:0] t [4];\n"
                "  logic [31:0] td [4]; logic [31:0] tl [4];\n"
                "  for (genvar g=0;g<4;g++) begin : L assign u[g]=a*b; end\n"
                "  always_comb begin\n"
                "    t=u; if (en) t[3]=d;\n"
                "    td='{default: a*b}; if (en) td[3]=d;\n"
                "    tl=u; for (int i=0;i<4;i++) if (en) tl[i]=d;\n"
                "  end\n"
                "  ch_d #(.N(1)) ud0(.en, .a(a[15:0]), .b(b[15:0]), .d, .y(y_d0), .y_disj(y_d0_disj));\n"
                "  ch_d #(.N(4)) ud1(.en, .a(a[15:0]), .b(b[15:0]), .d, .y(y_d1), .y_disj(y_d1_disj));\n"
                "  assign y_a = {24'd0, t[3][7:0]} ^ a;\n"
                "  assign y_b = td[3][5] ^ a[0];\n"
                "  assign y_c = {24'd0, tl[3][7:0]} ^ a;\n"
                "endmodule\n",
            )
            p34, d34, _ = _run_lde_json([sv34], "top", timeout_s=20)
            self.assertEqual(p34.returncode, 0, p34.stderr)
            e34 = _paths_by_ep(d34)
            self.assertAlmostEqual(e34["top.y_a"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(e34["top.y_b"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(e34["top.y_c"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(e34["top.y_d0"]["comb_fo4"], 17.6, places=2)
            self.assertAlmostEqual(e34["top.y_d0_disj"]["comb_fo4"], 1.6, places=2)
            self.assertAlmostEqual(e34["top.y_d1"]["comb_fo4"], 17.6, places=2)
            self.assertAlmostEqual(e34["top.y_d1_disj"]["comb_fo4"], 1.6, places=2)

            # 2b. KEEP-A (whole-array alias q = u + struct-field write) and NOTE-A (Site B folded struct-field partial write).
            sv_ka = _write_file(
                os.path.join(td, "keep_a_note_a.sv"),
                "typedef struct packed { logic [31:0] f; logic [31:0] g; } s_t;\n"
                "module top #(parameter int Q=2)(\n"
                "  input logic en, input logic [31:0] a, b, d,\n"
                "  output logic [63:0] y1, y2, y3, y4,\n"
                "  output logic [31:0] y3f, y3g, y5f, y5g\n"
                ");\n"
                "  s_t u [4]; s_t u_fast [4];\n"
                "  s_t q1 [4]; s_t q2 [4]; s_t q3 [4]; s_t q4 [4]; s_t q5 [4];\n"
                "  for (genvar g=0; g<4; g++) begin : L assign u[g] = {d, d}; end\n"
                "  assign u_fast[0] = {a * b, d};\n"
                "  assign u_fast[1] = {d, d}; assign u_fast[2] = {d, d}; assign u_fast[3] = {d, d};\n"
                "  always_comb begin\n"
                "    q1 = u; q1[2].f = a * b;\n"
                "    q2 = u; if (en) q2[2].f = a * b;\n"
                "    q3 = u; q3[2].f[7:0] = (a * b) >> 1;\n"
                "    q4 = u_fast; q4[2].f = a + b;\n"
                "    q5[0] = {d, d}; q5[1] = {d, d}; q5[2] = {d, d}; q5[3] = {d, d};\n"
                "    q5[2].f[7:0] = (a * b) >> 1;\n"
                "  end\n"
                "  assign y1 = q1[Q] ^ {a, a};\n"
                "  assign y2 = q2[Q] ^ {a, a};\n"
                "  assign y3 = q3[Q] ^ {a, a};\n"
                "  assign y3f = q3[Q].f ^ a;\n"
                "  assign y3g = q3[Q].g ^ a;\n"
                "  assign y4 = q4[Q] ^ {a, a};\n"
                "  assign y5f = q5[Q].f ^ a;\n"
                "  assign y5g = q5[Q].g ^ a;\n"
                "endmodule\n",
            )
            pka, dka, _ = _run_lde_json([sv_ka], "top", timeout_s=20)
            self.assertEqual(pka.returncode, 0, pka.stderr)
            eka = _paths_by_ep(dka)
            self.assertAlmostEqual(eka["top.y1"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eka["top.y2"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eka["top.y3"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eka["top.y3f"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eka["top.y3g"]["comb_fo4"], 1.6, places=2)
            self.assertGreaterEqual(eka["top.y4"]["comb_fo4"], 5.6)
            self.assertAlmostEqual(eka["top.y5f"]["comb_fo4"], 21.6, places=2)
            self.assertAlmostEqual(eka["top.y5g"]["comb_fo4"], 1.6, places=2)

            # 3. Determinism & W27/M3 parity on combined KEEP-33 + KEEP-34 + KEEP-A + NOTE-A fixture.
            sv_mix = _write_file(
                os.path.join(td, "mix3334.sv"),
                "typedef struct packed { logic [31:0] f; logic [31:0] g; } s_t;\n"
                "module top #(parameter int Q=2)(\n"
                "  input logic en, input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y33, y34, y5f, y5g,\n"
                "  output logic [63:0] yst, y1a, output logic yd\n"
                ");\n"
                "  logic [31:0] t [4]; s_t q [4]; s_t uq [4]; s_t q1 [4]; s_t q5 [4];\n"
                "  logic [31:0] u [4]; logic [31:0] tc [4]; logic [31:0] m;\n"
                "  for (genvar g=0;g<4;g++) begin : L assign u[g]=a*b; assign uq[g]={d,d}; end\n"
                "  always_comb begin\n"
                "    t[0]=d; t[1]=d; t[2]=d; t[3]=d; t[2][7:0]=(a*b)>>1;\n"
                "    q[0]={d,d}; q[1]={d,d}; q[2]={d,d}; q[3]={d,d}; q[2].f=a*b;\n"
                "    q1=uq; q1[2].f=a*b;\n"
                "    q5[0]={d,d}; q5[1]={d,d}; q5[2]={d,d}; q5[3]={d,d}; q5[2].f[7:0]=(a*b)>>1;\n"
                "    tc=u; if (en) tc[3]=d;\n"
                "    m[31:16]=a[15:0]*b[15:0]; for (int i=0;i<32;i++) if (en) m[i]=d[i];\n"
                "  end\n"
                "  assign y33 = t[Q] ^ a;\n"
                "  assign yst = q[Q] ^ {a, a};\n"
                "  assign y1a = q1[Q] ^ {a, a};\n"
                "  assign y5f = q5[Q].f ^ a;\n"
                "  assign y5g = q5[Q].g ^ a;\n"
                "  assign y34 = {24'd0, tc[3][7:0]} ^ a;\n"
                "  assign yd = m[31] ^ a[0];\n"
                "endmodule\n",
            )
            pm0, dm0, _ = _run_lde_json([sv_mix], "top", env_extra={"LDE_O1_MEMO": "0"}, timeout_s=20)
            pm1, dm1, _ = _run_lde_json([sv_mix], "top", env_extra={"LDE_O1_MEMO": "1"}, timeout_s=20)
            pm3, dm3, _ = _run_lde_json([sv_mix], "top", env_extra={"LDE_W27_AGREE": "1", "LDE_M3_SHADOW": "1"}, timeout_s=20)
            pw2, dw2, _ = _run_lde_json([sv_mix], "top", extra_args=("--workers", "2"), timeout_s=20)
            for tag, pr in (("m0", pm0), ("m1", pm1), ("m3", pm3), ("w2", pw2)):
                self.assertEqual(pr.returncode, 0, (tag, pr.stderr))
                self.assertNotIn("reconcile=MISMATCH", pr.stdout + pr.stderr, tag)
            base_j = json.dumps(dm0["paths"], sort_keys=True)
            for tag, dj in (("m1", dm1), ("m3", dm3), ("w2", dw2)):
                self.assertEqual(json.dumps(dj["paths"], sort_keys=True), base_j, tag)

            # 4. Tier-3 cache invalidation for KEEP-33, KEEP-34, KEEP-A, and NOTE-A.
            cpath = os.path.join(td, "k3334.cache")
            svc = os.path.join(td, "k3334_cache.sv")
            tmpl = (
                "typedef struct packed { logic [31:0] f; logic [31:0] g; } s_t;\n"
                "module top #(parameter int Q=2)(\n"
                "  input logic en, input logic [31:0] a, b, d,\n"
                "  output logic [31:0] y33, y34, y5f,\n"
                "  output logic [63:0] yst, y1a, output logic yd\n"
                ");\n"
                "  logic [31:0] t [4]; s_t q [4]; s_t uq [4]; s_t q1 [4]; s_t q5 [4];\n"
                "  logic [31:0] u [4]; logic [31:0] tc [4]; logic [31:0] m;\n"
                "  for (genvar g=0;g<4;g++) begin : L assign u[g]=@@UA@@; assign uq[g]={d,d}; end\n"
                "  always_comb begin\n"
                "    t[0]=d; t[1]=d; t[2]=d; t[3]=d; t[2][7:0]=@@TA@@;\n"
                "    q[0]={d,d}; q[1]={d,d}; q[2]={d,d}; q[3]={d,d}; q[2].f=@@QA@@;\n"
                "    q1=uq; q1[2].f=@@Q1A@@;\n"
                "    q5[0]={d,d}; q5[1]={d,d}; q5[2]={d,d}; q5[3]={d,d}; q5[2].f[7:0]=@@Q5A@@;\n"
                "    tc=u; if (en) tc[3]=d;\n"
                "    m[31:16]=@@MA@@; for (int i=0;i<32;i++) if (en) m[i]=d[i];\n"
                "  end\n"
                "  assign y33 = t[Q] ^ a;\n"
                "  assign yst = q[Q] ^ {a, a};\n"
                "  assign y1a = q1[Q] ^ {a, a};\n"
                "  assign y5f = q5[Q].f ^ a;\n"
                "  assign y34 = {24'd0, tc[3][7:0]} ^ a;\n"
                "  assign yd = m[31] ^ a[0];\n"
                "endmodule\n"
            )

            def _render_tmpl(cfg):
                s = tmpl
                for rk, rv in cfg.items():
                    s = s.replace(f"@@{rk}@@", rv)
                return s

            full_cfg = dict(
                UA="a*b", TA="(a*b)>>1", QA="a*b", Q1A="a*b",
                Q5A="(a*b)>>1", MA="a[15:0]*b[15:0]",
            )
            edits = [
                ("TA", "d[7:0]", "top.y33", 1.6),
                ("QA", "d", "top.yst", 1.6),
                ("Q1A", "d", "top.y1a", 1.6),
                ("Q5A", "d[7:0]", "top.y5f", 1.6),
                ("UA", "d", "top.y34", 1.6),
                ("MA", "d[15:0]", "top.yd", 1.6),
            ]
            for ek, new_v, ep_nm, exp_v in edits:
                if os.path.exists(cpath):
                    os.remove(cpath)
                _write_file(svc, _render_tmpl(full_cfg))
                pi, di, _ = _run_lde_json([svc], "top", ("--cache", cpath), timeout_s=20)
                self.assertEqual(pi.returncode, 0, pi.stderr)
                mod_cfg = dict(full_cfg)
                mod_cfg[ek] = new_v
                _write_file(svc, _render_tmpl(mod_cfg))
                pu, du, _ = _run_lde_json([svc], "top", ("--cache", cpath), timeout_s=20)
                pc, dc, _ = _run_lde_json([svc], "top", ("--no-cache",), timeout_s=20)
                self.assertEqual(pu.returncode, 0, pu.stderr)
                self.assertEqual(pc.returncode, 0, pc.stderr)
                self.assertAlmostEqual(_paths_by_ep(du)[ep_nm]["comb_fo4"], exp_v, places=2, msg=ek)
                self.assertEqual(
                    json.dumps(du["paths"], sort_keys=True),
                    json.dumps(dc["paths"], sort_keys=True),
                    ek,
                )

            # 5. Ruling 1 function repros (>= merge-base values, rc=0).
            sv_r1 = _write_file(
                os.path.join(td, "r1.sv"),
                "module top(input logic [31:0] a, b, d, input logic [3:0] n,\n"
                "           output logic [31:0] fs1, fw, fpc, frp, n2, c_xoreq);\n"
                "  function automatic logic [31:0] f_s1(input logic [31:0] x, z);\n"
                "    logic [31:0] r; r = x; for (int i = 0; i < 4; i++) r = r + z; return r;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_w(input logic [31:0] x, z, input logic [3:0] k);\n"
                "    logic [31:0] r; int i; r = x; i = 0; while (i < k) begin r = r + z; i = i + 1; end return r;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_pc(input logic [31:0] x);\n"
                "    logic [31:0] c; c = 0; for (int i = 0; i < 4; i++) if (x[i]) c = c + 1; return c;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_rp(input logic [31:0] x, z);\n"
                "    logic [31:0] r; r = x; repeat (4) r = r + z; return r;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_n2(input logic [31:0] x, z);\n"
                "    return (x * z) ^ x;\n"
                "  endfunction\n"
                "  function automatic logic [31:0] f_xoreq(input logic [31:0] x, z);\n"
                "    logic [31:0] r; r = x * z; r ^= 32'd0; return r;\n"
                "  endfunction\n"
                "  assign fs1 = f_s1(a, d);\n"
                "  assign fw = f_w(a, d, n);\n"
                "  assign fpc = f_pc(a);\n"
                "  assign frp = f_rp(a, d);\n"
                "  assign n2 = f_n2(a, b);\n"
                "  assign c_xoreq = f_xoreq(a, b);\n"
                "endmodule\n",
            )
            pr1, dr1, _ = _run_lde_json([sv_r1], "top", timeout_s=20)
            self.assertEqual(pr1.returncode, 0, pr1.stderr)
            er1 = _paths_by_ep(dr1)
            for ep_nm, floor_v in (
                ("top.fs1", 10.0), ("top.fw", 10.0), ("top.fpc", 3.6),
                ("top.frp", 10.0), ("top.n2", 21.6), ("top.c_xoreq", 20.0),
            ):
                self.assertIn(ep_nm, er1)
                self.assertGreaterEqual(er1[ep_nm]["comb_fo4"], floor_v, ep_nm)


if __name__ == "__main__":
    unittest.main()
