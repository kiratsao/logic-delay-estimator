#!/usr/bin/env python3
"""PR #2 Round 24 review regression suite (KEEP-73..78, KEEP-69r, KEEP-72r)."""

import json
import os
import random
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")


def _run_lde_json(sv_files, top, extra_args=(), env_extra=None, timeout_s=60):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r24_") as td:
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
        dt = time.monotonic() - t0
        data = None
        if os.path.isfile(out_j):
            with open(out_j, "r", encoding="utf-8") as fh:
                data = json.load(fh)
        return proc, data, dt


def _run_lde_cache(sv_file, top="top", timeout_s=60):
    with tempfile.TemporaryDirectory(prefix="lde_pr2r24c_") as td:
        out1 = os.path.join(td, "out1.json")
        out2 = os.path.join(td, "out2.json")
        cdir = os.path.join(td, "cache")
        base = [
            sys.executable, "-B", os.path.join(SRC, "lde.py"),
            "--top", top, "--no-report", "--max-paths", "100000",
            "--format", "json", "--cache", cdir,
        ]
        env = os.environ.copy()
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        p1 = subprocess.run(base + ["-o", out1, sv_file], cwd=ROOT, env=env,
                            capture_output=True, text=True, timeout=timeout_s)
        p2 = subprocess.run(base + ["-o", out2, sv_file], cwd=ROOT, env=env,
                            capture_output=True, text=True, timeout=timeout_s)
        d1 = None
        if os.path.isfile(out1):
            with open(out1, "r", encoding="utf-8") as fh:
                d1 = json.load(fh)
        d2 = None
        if os.path.isfile(out2):
            with open(out2, "r", encoding="utf-8") as fh:
                d2 = json.load(fh)
        return (p1, d1), (p2, d2)


def _ep_delays(data):
    return {p["endpoint"]: p["comb_fo4"] for p in (data or {}).get("paths") or []}


def _write_file(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    return path


def _gen_k73(seed_order=(0, 1, 2, 3), plus_colon=False, struct_ff=False):
    def sl(idx, hi):
        if plus_colon:
            return f"m[{idx}][3+:5]" if hi else f"m[{idx}][0+:5]"
        return f"m[{idx}][7:3]" if hi else f"m[{idx}][4:0]"

    seeds = "\n".join(f"    m[{i}] = q[{i}];" for i in seed_order)
    if struct_ff:
        header = (
            "module top(input logic clk, input logic [7:0] q [0:3], input logic [31:0] a, c, b, e,\n"
            "           input logic [1:0] jdx, output logic [7:0] y, output logic [4:0] z0_q);\n"
            "  typedef struct packed { logic [2:0] hi; logic [4:0] lo; } s_t;\n"
            "  s_t m [0:3];\n"
        )
        tail = "  assign y = m[jdx];\n  always_ff @(posedge clk) z0_q <= m[0][4:0];\nendmodule\n"
    else:
        header = (
            "module top(input logic [7:0] q [0:3], input logic [31:0] a, c, b, e,\n"
            "           input logic [1:0] jdx, output logic [7:0] y, output logic [4:0] z);\n"
            "  logic [7:0] m [0:3];\n"
        )
        tail = f"  assign y = m[jdx];\n  assign z = {sl(0, False)};\nendmodule\n"
    return (
        header
        + "  always_comb begin\n"
        + seeds + "\n"
        + f"    if (b[0]) {sl(0, True)} = {sl(0, False)} ^ a[4:0];\n"
        + f"    if (b[1]) {sl(1, False)} = {sl(0, True)} ^ a[4:0];\n"
        + f"    if (b[2]) {sl(1, True)} = {sl(1, False)} ^ a[4:0];\n"
        + f"    if (b[3]) {sl(2, False)} = {sl(1, True)} ^ a[4:0];\n"
        + f"    if (b[4]) {sl(2, True)} = {sl(2, False)} ^ a[4:0];\n"
        + f"    if (b[5]) {sl(3, False)} = {sl(2, True)} ^ a[4:0];\n"
        + f"    if (b[6]) {sl(3, True)} = {sl(3, False)} ^ a[4:0];\n"
        + f"    if (e[0]) {sl(3, False)} = {sl(3, True)} + c[4:0];\n"
        + f"    if (e[1]) {sl(2, True)} = {sl(3, False)} + c[4:0];\n"
        + f"    if (e[2]) {sl(2, False)} = {sl(2, True)} + c[4:0];\n"
        + f"    if (e[3]) {sl(1, True)} = {sl(2, False)} + c[4:0];\n"
        + f"    if (e[4]) {sl(1, False)} = {sl(1, True)} + c[4:0];\n"
        + f"    if (e[5]) {sl(0, True)} = {sl(1, False)} + c[4:0];\n"
        + f"    if (e[6]) {sl(0, False)} = {sl(0, True)} + c[4:0];\n"
        + "  end\n"
        + tail
    )


def _gen_k73_perm(seed):
    rng = random.Random(seed)
    nodes = [(i, s) for i in range(4) for s in (0, 1)]
    rng.shuffle(nodes)
    lines = [
        "module top(input logic [7:0] q [0:3], input logic [31:0] a, b, c, e, input logic [1:0] jdx,",
        "           output logic [7:0] y, output logic [4:0] z);",
        "  logic [7:0] m [0:3];",
        "  always_comb begin",
        "    m[0] = q[0]; m[1] = q[1]; m[2] = q[2]; m[3] = q[3];",
    ]

    def sl(idx, hi):
        return f"m[{idx}][7:3]" if hi else f"m[{idx}][4:0]"

    for k in range(len(nodes) - 1):
        i0, s0 = nodes[k]
        i1, s1 = nodes[k + 1]
        lines.append(f"    if (b[{k}]) {sl(i1, s1)} = {sl(i0, s0)} ^ a[4:0];")
    for k in range(len(nodes) - 1, 0, -1):
        i0, s0 = nodes[k]
        i1, s1 = nodes[k - 1]
        lines.append(f"    if (e[{len(nodes) - 1 - k}]) {sl(i1, s1)} = {sl(i0, s0)} + c[4:0];")
    i_end, s_end = nodes[0]
    lines += [
        "  end",
        "  assign y = m[jdx];",
        f"  assign z = {sl(i_end, s_end)};",
        "endmodule",
    ]
    return "\n".join(lines) + "\n"


SV_K74_FN = (
    "module top(input logic [31:0] a, output logic [31:0] y);\n"
    "  function automatic logic [31:0] f(input logic [7:0] x);\n"
    "    logic [31:0] r;\n"
    "    r = 0;\n"
    "    for (int i = 7; i >= 0; i--) begin\n"
    "      for (int j = 0; j < 3; j++)\n"
    "        if (r[4*j +: 4] >= 5) r[4*j +: 4] = r[4*j +: 4] + 3;\n"
    "      r = {r[30:0], x[i]};\n"
    "    end\n"
    "    return r;\n"
    "  endfunction\n"
    "  assign y = f(a[7:0]);\n"
    "endmodule\n"
)

SV_K74_HIER = (
    "module sub(input logic [7:0] a, output logic [31:0] y2);\n"
    "  function automatic logic [31:0] f(input logic [7:0] x);\n"
    "    logic [31:0] r;\n"
    "    r = 0;\n"
    "    for (int i = 7; i >= 0; i--) begin\n"
    "      for (int j = 0; j < 3; j++)\n"
    "        if (r[4*j +: 4] >= 5) r[4*j +: 4] = r[4*j +: 4] + 3;\n"
    "      r = {r[30:0], x[i]};\n"
    "    end\n"
    "    return r;\n"
    "  endfunction\n"
    "  assign y2 = f(a);\n"
    "endmodule\n"
    "module top(input logic [31:0] a, output logic [31:0] y);\n"
    "  sub u(.a(a[7:0]), .y2(y));\n"
    "endmodule\n"
)

SV_K74_MOD = (
    "module top(input logic [31:0] a, output logic [31:0] y2);\n"
    "  logic [31:0] r;\n"
    "  always_comb begin\n"
    "    r = 0;\n"
    "    for (int i = 7; i >= 0; i--) begin\n"
    "      for (int j = 0; j < 3; j++)\n"
    "        if (r[4*j +: 4] >= 5) r[4*j +: 4] = r[4*j +: 4] + 3;\n"
    "      r = {r[30:0], a[i]};\n"
    "    end\n"
    "    y2 = r;\n"
    "  end\n"
    "endmodule\n"
)

SV_K75_A = (
    "module top(input logic [7:0] q [0:3], input logic [31:0] a, b, c,\n"
    "           input logic [1:0] idx, jdx, output logic [7:0] y);\n"
    "  logic [7:0] m [0:3];\n"
    "  always_comb begin\n"
    "    for (int k = 0; k < 4; k++) m[k] = q[k];\n"
    "    for (int i = 0; i < 4; i++) begin\n"
    "      if (b[i]) m[i][2 +: 4] = m[i][idx +: 4] + a[3:0];\n"
    "      if (c[i]) m[i][0 +: 4] = m[i][2 +: 4] ^ a[7:4];\n"
    "    end\n"
    "  end\n"
    "  assign y = m[jdx];\n"
    "endmodule\n"
)

SV_K75_B = (
    "module top(input logic [7:0] q [0:7], input logic [31:0] a, d, e,\n"
    "           input logic [1:0] idx, jdx, output logic [7:0] y);\n"
    "  logic [7:0] m [0:1] [0:3];\n"
    "  always_comb begin\n"
    "    for (int k = 0; k < 4; k++) begin m[0][k] = q[k]; m[1][k] = q[k+4]; end\n"
    "    for (int i = 0; i < 3; i++) begin\n"
    "      m[1][3-i][2 +: 4] = m[0][1][jdx +: 4] + a[3:0];\n"
    "      if (d[i]) m[1][i][3 +: 4] = m[0][i][3 +: 4] ^ d[4:1];\n"
    "    end\n"
    "    for (int i = 0; i < 3; i++)\n"
    "      if (e[i]) m[1][i][6 -: 2] = m[1][3-i][2 +: 2] + a[11:10];\n"
    "  end\n"
    "  assign y = m[1][jdx];\n"
    "endmodule\n"
)


def _gen_k75_c(n):
    return (
        f"module top(input logic [31:0] a, b, c, input logic [7:0] q [0:{n - 1}],\n"
        "           input logic [2:0] idx, jdx, output logic [7:0] y);\n"
        f"  logic [7:0] m [0:{n - 1}];\n"
        "  always_comb begin\n"
        f"    for (int i = 0; i < {n}; i++) m[i] = q[i];\n"
        f"    for (int i = 0; i < {n}; i++) begin\n"
        "      if (b[i%32]) m[i][0 +: 5] = m[idx][2 +: 5] + a[4:0];\n"
        f"      if (c[i%32]) m[i][3 +: 5] = m[(i+1)%{n}][1 +: 5] + a[9:5];\n"
        "    end\n"
        "  end\n"
        "  assign y = m[jdx];\n"
        "endmodule\n"
    )


SV_K76 = (
    "module sub(input logic [31:0] a, input logic [3:0] s, output logic [31:0] y2);\n"
    "  always_comb begin\n"
    "    y2 = a;\n"
    "    y2[8*s[1:0] +: 8] = a[7:0] + 8'd1;\n"
    "  end\n"
    "endmodule\n"
    "module top(input logic [31:0] a, input logic [3:0] s, k,\n"
    "           output logic [31:0] y2, y0, yu);\n"
    "  always_comb begin\n"
    "    y2 = a;\n"
    "    y2[8*s[1:0] +: 8] = a[7:0] + 8'd1;\n"
    "    y0 = a;\n"
    "    y0[8*k[1:0] +: 8] = a[7:0] ^ 8'h55;\n"
    "  end\n"
    "  sub u(.a(a), .s(s), .y2(yu));\n"
    "endmodule\n"
)

SV_K76_2D_REDIRECT = (
    "module top(input logic [7:0] q [0:3], input logic [3:0] a, b,\n"
    "           input logic [1:0] idx, jdx, output logic [7:0] y);\n"
    "  logic [7:0] m [0:3];\n"
    "  always_comb begin\n"
    "    for (int k = 0; k < 4; k++) m[k] = q[k];\n"
    "    for (int i = 0; i < 4; i++)\n"
    "      if (b[i]) m[i][idx +: 4] = m[i][0 +: 4] + a;\n"
    "  end\n"
    "  assign y = m[jdx];\n"
    "endmodule\n"
)


def _gen_k69_res(n, width=32):
    return (
        f"module top(input logic [{width - 1}:0] a, b, d, e, output logic [{width - 1}:0] y, z);\n"
        "  always_comb begin\n"
        "    y = a; z = d;\n"
        f"    for (int i = 0; i < {n}; i++) begin\n"
        "      if (b[i]) y[i +: 4] = z[i +: 4] + y[(i+1) +: 4];\n"
        "      if (e[i]) z[i +: 4] = y[i +: 4] ^ z[(i+1) +: 4];\n"
        "    end\n"
        "  end\n"
        "endmodule\n"
    )


def _gen_k77(n=128):
    abits = (n - 1).bit_length()
    return (
        f"module top #(parameter int N={n})\n"
        f" (input logic clk, rst, we, re, input logic [{abits}-1:0] addr,\n"
        "  input logic [31:0] wdata, input logic [3:0] strb,\n"
        "  output logic [31:0] rdata, output logic [N-1:0] touched);\n"
        "  logic [31:0] r_q [N];\n"
        "  logic [31:0] wmask;\n"
        "  always_comb for (int b = 0; b < 4; b++) wmask[b*8 +: 8] = {8{strb[b]}};\n"
        "  for (genvar g = 0; g < N; g++) begin : g_csr\n"
        "    localparam logic [31:0] RO = (g % 3 == 0) ? 32'hFF00_0000 : (g % 3 == 1) ? 32'h0000_00FF : 32'h0;\n"
        f"    localparam logic [{abits}-1:0] ME = g;\n"
        "    logic sel; logic [31:0] nxt;\n"
        "    assign sel = we & (addr == ME);\n"
        "    always_comb begin\n"
        "      nxt = r_q[g];\n"
        "      for (int k = 0; k < 32; k++) if (sel && wmask[k] && !RO[k]) nxt[k] = wdata[k];\n"
        "    end\n"
        "    always_ff @(posedge clk) if (rst) r_q[g] <= '0; else r_q[g] <= nxt;\n"
        "    assign touched[g] = sel | (re & (addr == ME));\n"
        "  end\n"
        f"  always_comb begin rdata = '0; for (int i = 0; i < N; i++) if (addr == i[{abits}-1:0]) rdata = r_q[i]; end\n"
        "endmodule\n"
    )


def _gen_k78(w):
    return (
        f"module top #(parameter int N=2, parameter int W={w})(\n"
        "  input logic [N*W-1:0] a, b, output logic [N-1:0] ltbb, ltuu, ltub_nl, eqbb);\n"
        "  function automatic logic [W-1:0] brev(input logic [W-1:0] v);\n"
        "    for (int i = 0; i < W; i++) brev[i] = v[W-1-i];\n"
        "  endfunction\n"
        "  function automatic logic [W-1:0] ungray(input logic [W-1:0] g);\n"
        "    ungray[W-1] = g[W-1];\n"
        "    for (int i = W-2; i >= 0; i--) ungray[i] = ungray[i+1] ^ g[i];\n"
        "  endfunction\n"
        "  for (genvar g = 0; g < N; g++) begin : g_w\n"
        "    logic [W-1:0] ai, bi;\n"
        "    assign ai = a[g*W +: W]; assign bi = b[g*W +: W];\n"
        "    assign ltbb[g] = brev(ai) < brev(bi);\n"
        "    assign ltuu[g] = ungray(ai) < ungray(bi);\n"
        "    assign ltub_nl[g] = ungray(a[g*W +: W]) < brev(b[g*W +: W]);\n"
        "    assign eqbb[g] = brev(ai) == brev(bi);\n"
        "  end\n"
        "endmodule\n"
    )


SV_K72_RES = (
    "module top(input logic [7:0] q [0:3], input logic [7:0] a, input logic [3:0] b,\n"
    "           input logic [2:0] idx, input logic [1:0] jdx, output logic [7:0] y);\n"
    "  logic [7:0] m [0:3];\n"
    "  always_comb begin\n"
    "    for (int k = 0; k < 4; k++) m[k] = q[k];\n"
    "    for (int i = 0; i < 4; i++)\n"
    "      if (b[i]) m[i][idx] = m[i][0] ^ a[i];\n"
    "  end\n"
    "  assign y = m[jdx];\n"
    "endmodule\n"
)

SV_K72_UNPACKED_CTL = (
    "module top(input logic [7:0] d, input logic [1:0] i, j, output logic [7:0] y);\n"
    "  logic [7:0] u [0:3] [0:3];\n"
    "  always_comb begin\n"
    "    for (int r = 0; r < 4; r++)\n"
    "      for (int c = 0; c < 4; c++)\n"
    "        u[r][c] = '0;\n"
    "    u[i][j] = d;\n"
    "  end\n"
    "  assign y = u[0][0];\n"
    "endmodule\n"
)


class PR2ReviewRound24Test(unittest.TestCase):
    def test_01_keep73_and_keep74(self):
        with tempfile.TemporaryDirectory(prefix="lde_r24_s1_") as td:
            sv = _write_file(os.path.join(td, "k73.sv"), _gen_k73())
            p, d, dt = _run_lde_json([sv], "top", timeout_s=20)
            self.assertEqual(p.returncode, 0, p.stderr)
            ep = _ep_delays(d)
            self.assertAlmostEqual(ep["top.y"], 71.7, places=2)
            self.assertAlmostEqual(ep["top.z"], 57.2, places=2)
            self.assertLess(dt, 5.0)

            sv_ps = _write_file(os.path.join(td, "k73_ps.sv"), _gen_k73(plus_colon=True))
            pp, dp, _ = _run_lde_json([sv_ps], "top", timeout_s=20)
            self.assertEqual(pp.returncode, 0, pp.stderr)
            epp = _ep_delays(dp)
            self.assertAlmostEqual(epp["top.y"], 71.7, places=2)
            self.assertAlmostEqual(epp["top.z"], 57.2, places=2)

            sv_st = _write_file(os.path.join(td, "k73_st.sv"), _gen_k73(struct_ff=True))
            ps, ds, _ = _run_lde_json([sv_st], "top", timeout_s=20)
            self.assertEqual(ps.returncode, 0, ps.stderr)
            eps = _ep_delays(ds)
            self.assertAlmostEqual(eps["top.y"], 71.7, places=2)
            self.assertAlmostEqual(eps["top.z0_q_dpin"], 57.2, places=2)

            orders = ((3, 2, 1, 0), (2, 0, 3, 1), (1, 3, 0, 2))
            for idx, order in enumerate(orders):
                sv_o = _write_file(os.path.join(td, f"k73_o{idx}.sv"), _gen_k73(seed_order=order))
                po, do, _ = _run_lde_json([sv_o], "top", timeout_s=20)
                self.assertEqual(po.returncode, 0, (order, po.stderr))
                epo = _ep_delays(do)
                self.assertAlmostEqual(epo["top.y"], 71.7, places=2, msg=order)
                self.assertAlmostEqual(epo["top.z"], 57.2, places=2, msg=order)

            for seed in range(4):
                sv_pm = _write_file(os.path.join(td, f"k73_p{seed}.sv"), _gen_k73_perm(seed))
                ppm, dpm, _ = _run_lde_json([sv_pm], "top", timeout_s=20)
                self.assertEqual(ppm.returncode, 0, (seed, ppm.stderr))
                self.assertGreaterEqual(_ep_delays(dpm)["top.z"], 53.8, msg=seed)

            for label, sv_txt, checks in (
                ("k74_fn", SV_K74_FN, {"top.y": 203.7}),
                ("k74_hier", SV_K74_HIER, {"top.y": 203.7, "top.u.y2": 203.7}),
                ("k74_mod", SV_K74_MOD, {"top.y2": 62.4}),
            ):
                sv_k = _write_file(os.path.join(td, f"{label}.sv"), sv_txt)
                pk, dk, _ = _run_lde_json([sv_k], "top", timeout_s=20)
                self.assertEqual(pk.returncode, 0, (label, pk.stderr))
                epk = _ep_delays(dk)
                for ename, exp in checks.items():
                    self.assertAlmostEqual(epk[ename], exp, places=2, msg=(label, ename))

            if SRC not in sys.path:
                sys.path.insert(0, SRC)
            import fo4_state

            self.assertFalse(fo4_state.sym_key_may_alias("top.m[0][0+:4]", "top.m[0][4+:4]"))
            self.assertTrue(
                fo4_state.sym_key_may_alias("top.m[0][0+:4]", "top.m[0][4+:4]", ext_part_sel=False)
            )

    def test_02_keep75_keep76_keep69r_keep77_keep78_keep72r(self):
        with tempfile.TemporaryDirectory(prefix="lde_r24_s2_") as td:
            for label, sv_txt, min_y in (
                ("k75_a", SV_K75_A, 30.9),
                ("k75_b", SV_K75_B, 26.4),
                ("k75_c5", _gen_k75_c(5), 50.0),
                ("k75_c6", _gen_k75_c(6), 50.0),
            ):
                sv = _write_file(os.path.join(td, f"{label}.sv"), sv_txt)
                p, d, dt = _run_lde_json([sv], "top", timeout_s=20)
                self.assertEqual(p.returncode, 0, (label, p.stderr))
                self.assertGreaterEqual(_ep_delays(d)["top.y"], min_y, msg=label)
                self.assertLess(dt, 5.0, f"{label} took {dt:.2f}s")

            sv_76 = _write_file(os.path.join(td, "k76.sv"), SV_K76)
            p76, d76, _ = _run_lde_json([sv_76], "top", timeout_s=20)
            self.assertEqual(p76.returncode, 0, p76.stderr)
            ep76 = _ep_delays(d76)
            for req_ep in (
                "top.y2", "top.y2[8*s[1:0]+:8]",
                "top.y0", "top.y0[8*k[1:0]+:8]",
                "top.u.y2", "top.u.y2[8*s[1:0]+:8]",
            ):
                self.assertIn(req_ep, ep76)

            sv_76c = _write_file(os.path.join(td, "k76_2d.sv"), SV_K76_2D_REDIRECT)
            p76c, d76c, _ = _run_lde_json([sv_76c], "top", timeout_s=20)
            self.assertEqual(p76c.returncode, 0, p76c.stderr)
            ep76c = _ep_delays(d76c)
            self.assertIn("top.m[0]", ep76c)
            self.assertNotIn("top.m[0][idx+:4]", ep76c)

            sv_x64 = _write_file(os.path.join(td, "cross64.sv"), _gen_k69_res(64, 256))
            px, dx, dtx = _run_lde_json([sv_x64], "top", timeout_s=30)
            self.assertEqual(px.returncode, 0, px.stderr)
            epx = _ep_delays(dx)
            self.assertAlmostEqual(epx["top.y"], 581.6, places=2)
            self.assertAlmostEqual(epx["top.z"], 581.6, places=2)
            self.assertLess(dtx, 10.0, f"cross64 took {dtx:.2f}s")
            pxw, dxw, _ = _run_lde_json([sv_x64], "top", extra_args=("--workers", "2"), timeout_s=30)
            self.assertEqual(pxw.returncode, 0, pxw.stderr)
            self.assertEqual(_ep_delays(dxw), epx)

            sv_77 = _write_file(os.path.join(td, "k77_128.sv"), _gen_k77(128))
            p77, d77, dt77 = _run_lde_json([sv_77], "top", timeout_s=45)
            self.assertEqual(p77.returncode, 0, p77.stderr)
            ep77 = _ep_delays(d77)
            self.assertAlmostEqual(ep77["top.rdata"], 18.2, places=2)
            self.assertLess(dt77, 20.0, f"k77_128 took {dt77:.2f}s")
            p77w, d77w, dt77w = _run_lde_json([sv_77], "top", extra_args=("--workers", "2"), timeout_s=45)
            self.assertEqual(p77w.returncode, 0, p77w.stderr)
            self.assertEqual(_ep_delays(d77w), ep77)
            self.assertLess(dt77w, 20.0, f"k77_128 --workers 2 took {dt77w:.2f}s")

            for w, exp_lt, exp_eq in ((8, 6.0, 4.6), (16, 8.0, 6.0)):
                sv_78 = _write_file(os.path.join(td, f"k78_w{w}.sv"), _gen_k78(w))
                p78, d78, _ = _run_lde_json([sv_78], "top", timeout_s=20)
                self.assertEqual(p78.returncode, 0, (w, p78.stderr))
                ep78 = _ep_delays(d78)
                for g in (0, 1):
                    self.assertAlmostEqual(ep78[f"top.ltbb[{g}]"], exp_lt, places=2)
                    self.assertAlmostEqual(ep78[f"top.ltuu[{g}]"], exp_lt, places=2)
                    self.assertAlmostEqual(ep78[f"top.ltub_nl[{g}]"], exp_lt, places=2)
                    self.assertAlmostEqual(ep78[f"top.eqbb[{g}]"], exp_eq, places=2)

            # Dual-instance lane parameter override (both instantiation orders).
            for tag, inst_lines in (
                ("4_16", "  lane #(.W(4)) u0(a,b,s,y0);\n  lane #(.W(16)) u1(a,b,s,y1);\n"),
                ("16_4", "  lane #(.W(16)) u1(a,b,s,y1);\n  lane #(.W(4)) u0(a,b,s,y0);\n"),
            ):
                sv_lane2 = _write_file(
                    os.path.join(td, f"lane2_{tag}.sv"),
                    "module lane #(parameter int W=8)(input logic [31:0] a, b, input logic [2:0] s, output logic [31:0] y);\n"
                    "  logic [31:0] r[8];\n"
                    "  for (genvar i = 0; i < 8; i++) begin : g\n"
                    "    logic [W-1:0] t, u;\n"
                    "    assign t = a[W-1:0]; assign u = b[W-1:0] ^ i; assign r[i] = t + u;\n"
                    "  end\n"
                    "  assign y = r[s];\n"
                    "endmodule\n"
                    "module top(input logic [31:0] a, b, input logic [2:0] s, output logic [31:0] y0, y1);\n"
                    + inst_lines
                    + "endmodule\n",
                )
                pl2, dl2, _ = _run_lde_json([sv_lane2], "top", timeout_s=20)
                self.assertEqual(pl2.returncode, 0, (tag, pl2.stderr))
                epl2 = _ep_delays(dl2)
                self.assertAlmostEqual(epl2["top.y0"], 7.3, places=2, msg=tag)
                self.assertAlmostEqual(epl2["top.y1"], 11.3, places=2, msg=tag)

            # Dual-instance KEEP-78 submodule with W=8 and W=16.
            sv_78_dual = _write_file(
                os.path.join(td, "k78_dual.sv"),
                "module sub #(parameter int W=8)(input logic [W-1:0] a, b, output logic ltbb, eqbb);\n"
                "  function automatic logic [W-1:0] brev(input logic [W-1:0] v);\n"
                "    for (int i = 0; i < W; i++) brev[i] = v[W-1-i];\n"
                "  endfunction\n"
                "  for (genvar g = 0; g < 1; g++) begin : g_w\n"
                "    logic [W-1:0] ai, bi;\n"
                "    assign ai = a; assign bi = b;\n"
                "    assign ltbb = brev(ai) < brev(bi);\n"
                "    assign eqbb = brev(ai) == brev(bi);\n"
                "  end\n"
                "endmodule\n"
                "module top(input logic [15:0] a, b, output logic lt8, eq8, lt16, eq16);\n"
                "  sub #(.W(8)) u8(a[7:0], b[7:0], lt8, eq8);\n"
                "  sub #(.W(16)) u16(a, b, lt16, eq16);\n"
                "endmodule\n",
            )
            p78d, d78d, _ = _run_lde_json([sv_78_dual], "top", timeout_s=20)
            self.assertEqual(p78d.returncode, 0, p78d.stderr)
            ep78d = _ep_delays(d78d)
            self.assertAlmostEqual(ep78d["top.lt8"], 6.0, places=2)
            self.assertAlmostEqual(ep78d["top.eq8"], 4.6, places=2)
            self.assertAlmostEqual(ep78d["top.lt16"], 8.0, places=2)
            self.assertAlmostEqual(ep78d["top.eq16"], 6.0, places=2)

            # Anonymous generate-for with per-slot varying width and if-gen wrapping for-gen.
            sv_anon_if = _write_file(
                os.path.join(td, "k78_anon_if.sv"),
                "module sub_if #(parameter int W=8)(input logic [W-1:0] a, b, output logic if_lt);\n"
                "  function automatic logic [W-1:0] brev(input logic [W-1:0] v);\n"
                "    for (int i = 0; i < W; i++) brev[i] = v[W-1-i];\n"
                "  endfunction\n"
                "  if (W > 2) begin : g_if\n"
                "    for (genvar k = 0; k < 1; k++) begin : g_in\n"
                "      logic [W-1:0] xa, xb;\n"
                "      assign xa = a; assign xb = b;\n"
                "      assign if_lt = brev(xa) < brev(xb);\n"
                "    end\n"
                "  end\n"
                "endmodule\n"
                "module top(input logic [15:0] a, b, output logic [1:0] anon_lt, output logic if8, if16);\n"
                "  for (genvar j = 0; j < 2; j++) begin\n"
                "    logic [4+4*j-1:0] va, vb;\n"
                "    assign va = a[4+4*j-1:0]; assign vb = b[4+4*j-1:0];\n"
                "    assign anon_lt[j] = va < vb;\n"
                "  end\n"
                "  sub_if #(.W(8)) ui8(a[7:0], b[7:0], if8);\n"
                "  sub_if #(.W(16)) ui16(a, b, if16);\n"
                "endmodule\n",
            )
            pai, dai, _ = _run_lde_json([sv_anon_if], "top", timeout_s=20)
            self.assertEqual(pai.returncode, 0, pai.stderr)
            epai = _ep_delays(dai)
            self.assertAlmostEqual(epai["top.anon_lt[0]"], 4.0, places=2)
            self.assertAlmostEqual(epai["top.anon_lt[1]"], 6.0, places=2)
            self.assertAlmostEqual(epai["top.if8"], 6.0, places=2)
            self.assertAlmostEqual(epai["top.if16"], 8.0, places=2)

            # CaseGenerate (named/anon), IfGenerate fallback with unlabeled else (named/anon),
            # and negative genvar m<idx> -- all dual-instance W=8/W=16 (expected 6.0 / 8.0).
            sv_gen_edges = _write_file(
                os.path.join(td, "k78_gen_edges.sv"),
                "module sub_cg #(parameter int W=8)(input logic [W-1:0] a, b, output logic y);\n"
                "  function automatic logic [W-1:0] brev(input logic [W-1:0] v);\n"
                "    for (int i = 0; i < W; i++) brev[i] = v[W-1-i];\n"
                "  endfunction\n"
                "  case (1)\n"
                "    1: begin : g_c\n"
                "      for (genvar k = 0; k < 1; k++) begin : g_in\n"
                "        logic [W-1:0] xa, xb;\n"
                "        assign xa = a; assign xb = b;\n"
                "        assign y = brev(xa) < brev(xb);\n"
                "      end\n"
                "    end\n"
                "    default: assign y = 1'b0;\n"
                "  endcase\n"
                "endmodule\n"
                "module sub_cga #(parameter int W=8)(input logic [W-1:0] a, b, output logic y);\n"
                "  function automatic logic [W-1:0] brev(input logic [W-1:0] v);\n"
                "    for (int i = 0; i < W; i++) brev[i] = v[W-1-i];\n"
                "  endfunction\n"
                "  case (1)\n"
                "    1: begin\n"
                "      for (genvar k = 0; k < 1; k++) begin : g_in\n"
                "        logic [W-1:0] xa, xb;\n"
                "        assign xa = a; assign xb = b;\n"
                "        assign y = brev(xa) < brev(xb);\n"
                "      end\n"
                "    end\n"
                "    default: assign y = 1'b0;\n"
                "  endcase\n"
                "endmodule\n"
                "module sub_ife #(parameter int W=8)(input logic [W-1:0] a, b, output logic y);\n"
                "  function automatic logic [W-1:0] brev(input logic [W-1:0] v);\n"
                "    for (int i = 0; i < W; i++) brev[i] = v[W-1-i];\n"
                "  endfunction\n"
                "  if (W > 2) begin : g_if\n"
                "    for (genvar k = 0; k < 1; k++) begin : g_in\n"
                "      logic [W-1:0] xa, xb;\n"
                "      assign xa = a; assign xb = b;\n"
                "      assign y = brev(xa) < brev(xb);\n"
                "    end\n"
                "  end else begin\n"
                "    assign y = 1'b0;\n"
                "  end\n"
                "endmodule\n"
                "module sub_ifea #(parameter int W=8)(input logic [W-1:0] a, b, output logic y);\n"
                "  function automatic logic [W-1:0] brev(input logic [W-1:0] v);\n"
                "    for (int i = 0; i < W; i++) brev[i] = v[W-1-i];\n"
                "  endfunction\n"
                "  if (W > 2) begin\n"
                "    for (genvar k = 0; k < 1; k++) begin : g_in\n"
                "      logic [W-1:0] xa, xb;\n"
                "      assign xa = a; assign xb = b;\n"
                "      assign y = brev(xa) < brev(xb);\n"
                "    end\n"
                "  end else begin\n"
                "    assign y = 1'b0;\n"
                "  end\n"
                "endmodule\n"
                "module sub_neg #(parameter int W=8)(input logic [W-1:0] a, b, output logic [1:0] y);\n"
                "  function automatic logic [W-1:0] brev(input logic [W-1:0] v);\n"
                "    for (int i = 0; i < W; i++) brev[i] = v[W-1-i];\n"
                "  endfunction\n"
                "  for (genvar g = -2; g < 0; g++) begin : g_neg\n"
                "    logic [W-1:0] xa, xb;\n"
                "    assign xa = a; assign xb = b;\n"
                "    assign y[g + 2] = brev(xa) < brev(xb);\n"
                "  end\n"
                "endmodule\n"
                "module sub_bare_sib #(parameter int W=8)(input logic [W-1:0] a, b, output logic y);\n"
                "  function automatic logic [W-1:0] brev(input logic [W-1:0] v);\n"
                "    for (int i = 0; i < W; i++) brev[i] = v[W-1-i];\n"
                "  endfunction\n"
                "  if (1) begin : g_sib\n"
                "    for (genvar k = 0; k < 1; k++) begin : g_in\n"
                "      logic [3:0] xa, xb;\n"
                "      assign xa = a[3:0]; assign xb = b[3:0];\n"
                "    end\n"
                "  end\n"
                "  if (W > 2)\n"
                "    for (genvar k = 0; k < 1; k++) begin : g_in\n"
                "      logic [W-1:0] xa, xb;\n"
                "      assign xa = a; assign xb = b;\n"
                "      assign y = brev(xa) < brev(xb);\n"
                "    end\n"
                "endmodule\n"
                "module sub_nested_if_sib #(parameter int W=8)(input logic [W-1:0] a, b, output logic y);\n"
                "  function automatic logic [W-1:0] brev(input logic [W-1:0] v);\n"
                "    for (int i = 0; i < W; i++) brev[i] = v[W-1-i];\n"
                "  endfunction\n"
                "  if (1) begin : g_sib\n"
                "    if (1) begin : g_if\n"
                "      for (genvar k = 0; k < 1; k++) begin : g_in\n"
                "        logic [3:0] xa, xb;\n"
                "        assign xa = a[3:0]; assign xb = b[3:0];\n"
                "      end\n"
                "    end\n"
                "  end\n"
                "  case (1)\n"
                "    1: if (W > 2) begin : g_if\n"
                "      for (genvar k = 0; k < 1; k++) begin : g_in\n"
                "        logic [W-1:0] xa, xb;\n"
                "        assign xa = a; assign xb = b;\n"
                "        assign y = brev(xa) < brev(xb);\n"
                "      end\n"
                "    end\n"
                "    default: assign y = 1'b0;\n"
                "  endcase\n"
                "endmodule\n"
                "module sub_if_if_sib #(parameter int W=8)(input logic [W-1:0] a, b, output logic y);\n"
                "  function automatic logic [W-1:0] brev(input logic [W-1:0] v);\n"
                "    for (int i = 0; i < W; i++) brev[i] = v[W-1-i];\n"
                "  endfunction\n"
                "  if (1) begin : g_sib\n"
                "    if (1) begin : g_if\n"
                "      for (genvar k = 0; k < 1; k++) begin : g_in\n"
                "        logic [3:0] xa, xb;\n"
                "        assign xa = a[3:0]; assign xb = b[3:0];\n"
                "      end\n"
                "    end\n"
                "  end\n"
                "  if (W > 2)\n"
                "    if (W > 4) begin : g_if\n"
                "      for (genvar k = 0; k < 1; k++) begin : g_in\n"
                "        logic [W-1:0] xa, xb;\n"
                "        assign xa = a; assign xb = b;\n"
                "        assign y = brev(xa) < brev(xb);\n"
                "      end\n"
                "    end\n"
                "endmodule\n"
                "module top(input logic [15:0] a, b,\n"
                "           output logic cg8, cg16, ca8, ca16, ie8, ie16, ia8, ia16,\n"
                "           output logic bs8, bs16, ni8, ni16, ii8, ii16,\n"
                "           output logic [1:0] n8, n16);\n"
                "  sub_cg #(.W(8)) uc8(a[7:0], b[7:0], cg8);\n"
                "  sub_cg #(.W(16)) uc16(a, b, cg16);\n"
                "  sub_cga #(.W(8)) uca8(a[7:0], b[7:0], ca8);\n"
                "  sub_cga #(.W(16)) uca16(a, b, ca16);\n"
                "  sub_ife #(.W(8)) uie8(a[7:0], b[7:0], ie8);\n"
                "  sub_ife #(.W(16)) uie16(a, b, ie16);\n"
                "  sub_ifea #(.W(8)) uia8(a[7:0], b[7:0], ia8);\n"
                "  sub_ifea #(.W(16)) uia16(a, b, ia16);\n"
                "  sub_bare_sib #(.W(8)) ubs8(a[7:0], b[7:0], bs8);\n"
                "  sub_bare_sib #(.W(16)) ubs16(a, b, bs16);\n"
                "  sub_nested_if_sib #(.W(8)) uni8(a[7:0], b[7:0], ni8);\n"
                "  sub_nested_if_sib #(.W(16)) uni16(a, b, ni16);\n"
                "  sub_if_if_sib #(.W(8)) uii8(a[7:0], b[7:0], ii8);\n"
                "  sub_if_if_sib #(.W(16)) uii16(a, b, ii16);\n"
                "  sub_neg #(.W(8)) un8(a[7:0], b[7:0], n8);\n"
                "  sub_neg #(.W(16)) un16(a, b, n16);\n"
                "endmodule\n",
            )
            pge, dge, _ = _run_lde_json([sv_gen_edges], "top", timeout_s=30)
            self.assertEqual(pge.returncode, 0, pge.stderr)
            epge = _ep_delays(dge)
            for ep8 in (
                "top.cg8", "top.ca8", "top.ie8", "top.ia8",
                "top.bs8", "top.ni8", "top.ii8",
                "top.n8", "top.un8.y[0]", "top.un8.y[1]",
            ):
                self.assertAlmostEqual(epge[ep8], 6.0, places=2, msg=ep8)
            for ep16 in (
                "top.cg16", "top.ca16", "top.ie16", "top.ia16",
                "top.bs16", "top.ni16", "top.ii16",
                "top.n16", "top.un16.y[0]", "top.un16.y[1]",
            ):
                self.assertAlmostEqual(epge[ep16], 8.0, places=2, msg=ep16)

            sv_72 = _write_file(os.path.join(td, "k72r.sv"), SV_K72_RES)
            p72, d72, _ = _run_lde_json([sv_72], "top", timeout_s=20)
            self.assertEqual(p72.returncode, 0, p72.stderr)
            self.assertAlmostEqual(_ep_delays(d72)["top.y"], 10.1, places=2)

            sv_72c = _write_file(os.path.join(td, "k72_unp.sv"), SV_K72_UNPACKED_CTL)
            p72c, d72c, _ = _run_lde_json([sv_72c], "top", timeout_s=20)
            self.assertEqual(p72c.returncode, 0, p72c.stderr)
            self.assertNotIn("ArtificialDynWriteSel", json.dumps(d72c))

    def test_03_determinism_w27_and_m3_shadow(self):
        with tempfile.TemporaryDirectory(prefix="lde_r24_s3_") as td:
            cases = (
                ("k73", _gen_k73()),
                ("k74_fn", SV_K74_FN),
                ("k75_a", SV_K75_A),
                ("k76", SV_K76),
                ("k78_w8", _gen_k78(8)),
                ("k72r", SV_K72_RES),
            )
            for label, sv_txt in cases:
                sv = _write_file(os.path.join(td, f"{label}.sv"), sv_txt)
                pb, db, _ = _run_lde_json([sv], "top", timeout_s=30)
                self.assertEqual(pb.returncode, 0, (label, pb.stderr))
                base_ep = _ep_delays(db)

                pwk, dwk, _ = _run_lde_json([sv], "top", extra_args=("--workers", "2"), timeout_s=30)
                self.assertEqual(pwk.returncode, 0, (label, "wk2", pwk.stderr))
                self.assertEqual(_ep_delays(dwk), base_ep, (label, "wk2"))

                (pc1, dc1), (pc2, dc2) = _run_lde_cache(sv, timeout_s=30)
                self.assertEqual(pc1.returncode, 0, (label, "cache1", pc1.stderr))
                self.assertEqual(pc2.returncode, 0, (label, "cache2", pc2.stderr))
                self.assertEqual(_ep_delays(dc1), base_ep, (label, "cache1"))
                self.assertEqual(_ep_delays(dc2), base_ep, (label, "cache2"))

                p0, d0, _ = _run_lde_json([sv], "top", env_extra={"LDE_O1_MEMO": "0"}, timeout_s=30)
                self.assertEqual(p0.returncode, 0, (label, "o1_0", p0.stderr))
                self.assertEqual(_ep_delays(d0), base_ep, (label, "o1_0"))

                pm3, dm3, _ = _run_lde_json(
                    [sv], "top",
                    env_extra={"LDE_W27_AGREE": "1", "LDE_M3_SHADOW": "1"},
                    timeout_s=45,
                )
                self.assertEqual(pm3.returncode, 0, (label, "m3", pm3.stderr))
                self.assertEqual(_ep_delays(dm3), base_ep, (label, "m3"))
                m3_lines = ((pm3.stdout or "") + "\n" + (pm3.stderr or "")).splitlines()
                m3_ok = [
                    ln for ln in m3_lines
                    if "M3-SHADOW" in ln and "reconcile=OK" in ln and "sound=yes" in ln
                ]
                m3_bad = [
                    ln for ln in m3_lines
                    if ("reconcile=" in ln and "reconcile=OK" not in ln)
                    or ("sound=" in ln and "sound=yes" not in ln)
                ]
                self.assertGreater(len(m3_ok), 0, (label, "no M3-SHADOW lines"))
                self.assertEqual(m3_bad, [], (label, m3_bad[:5]))


if __name__ == "__main__":
    unittest.main()
