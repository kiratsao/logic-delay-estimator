#!/usr/bin/env python3
"""PR #2 Round 29 review regression suite (KEEP-90, KEEP-91, KEEP-92, KEEP-93)."""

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
TESTS = os.path.join(ROOT, "tests")
if TESTS not in sys.path:
    sys.path.insert(0, TESTS)

import _lde_test_util as _test_util
import test_pr2_review_round27 as r27

SV_K90 = """\
module top(input logic clk, input logic [48:0] a, input logic [31:0] b, c, d, e, output logic [4:0] z2);
  logic [48:0] m;
  always_comb begin
    m = a;
    m[28:24] = m[24:20] ^ c[0 +: 5];
    m[32:28] = m[28:24] + c[1 +: 5];
    m[40:36] = m[36:32] ^ c[2 +: 5];
    if (b[3]) m[44:40] = m[40:36] + c[3 +: 5];
    m[48:44] = m[44:40] ^ c[4 +: 5];
    if (b[5]) m[8:4] = m[32:28] + c[5 +: 5];
    m[16:12] = m[48:44] ^ c[8 +: 5];
    if (b[9]) m[20:16] = m[16:12] + c[9 +: 5];
    if (b[10]) m[4:0] = m[20:16] ^ c[10 +: 5];
    m[8:4] = m[4:0] + c[11 +: 5];
    m[12:8] = m[8:4] ^ c[12 +: 5];
    m[16:12] = m[12:8] + c[13 +: 5];
  end
  assign z2 = m[12:8];
endmodule
"""

SV_K91_PS = """\
module top(input logic [31:0] b, c, input logic [7:0] q [0:7], output logic [4:0] z);
  logic [3:0][7:0] m;
  always_comb begin
    for (int i = 0; i < 4; i++) m[i] = q[i];
    m[1][0 +: 5] = m[0][3 +: 5] ^ c[0 +: 5];
    m[1][3 +: 5] = m[1][0 +: 5] + c[1 +: 5];
    m[2][0 +: 5] = m[1][3 +: 5] ^ c[2 +: 5];
    m[2][3 +: 5] = m[2][0 +: 5] + c[3 +: 5];
  end
  assign z = m[2][0 +: 5];
endmodule
"""

SV_K91_UNPK = SV_K91_PS.replace("logic [3:0][7:0] m;", "logic [7:0] m [0:3];")
SV_K91_COL = SV_K91_PS.replace("[0 +: 5]", "[4:0]").replace("[3 +: 5]", "[7:3]")

SV_K91_3SL = """\
module top(input logic [31:0] c, input logic [11:0] q [0:3], output logic [4:0] z_lo, output logic [4:0] z_hi);
  logic [3:0][11:0] m;
  always_comb begin
    for (int i = 0; i < 4; i++) m[i] = q[i];
    m[1][0 +: 5] = m[0][6 +: 5] ^ c[0 +: 5];
    m[1][3 +: 5] = m[1][0 +: 5] + c[1 +: 5];
    m[1][6 +: 5] = m[1][3 +: 5] ^ c[2 +: 5];
  end
  assign z_lo = m[1][0 +: 5];
  assign z_hi = m[1][6 +: 5];
endmodule
"""

SV_K91_2CYC = """\
module top(input logic [31:0] c, input logic [7:0] q [0:3], output logic [4:0] z);
  logic [3:0][7:0] m;
  always_comb begin
    for (int i = 0; i < 4; i++) m[i] = q[i];
    m[1][0 +: 5] = m[1][3 +: 5] ^ c[0 +: 5];
    m[1][3 +: 5] = m[1][0 +: 5] + c[1 +: 5];
  end
  assign z = m[1][0 +: 5];
endmodule
"""


def _gen_two_tail_unblocked(rev=False):
    stmts = [
        "    if (b[0]) m[8:4] = m[4:0] ^ c[0 +: 5];",
        "    if (b[1]) m[12:8] = m[8:4] + c[1 +: 5];",
        "    if (b[2]) m[16:12] = m[12:8] ^ c[2 +: 5];",
        "    if (b[3]) m[20:16] = m[16:12] + c[3 +: 5];",
        "    if (b[4]) m[24:20] = m[20:16] ^ c[4 +: 5];",
        "    if (b[5]) m[28:24] = m[24:20] + c[5 +: 5];",
        "    if (b[6]) m[4:0] = m[28:24] ^ c[6 +: 5];",
        "    if (b[7]) m[32:28] = a[32:28] + c[7 +: 5];",
        "    if (b[8]) m[36:32] = m[32:28] ^ c[8 +: 5];",
        "    if (b[9]) m[8:4] = m[36:32] + c[9 +: 5];",
        "    if (b[10]) m[40:36] = a[40:36] ^ c[10 +: 5];",
        "    if (b[11]) m[44:40] = m[40:36] + c[11 +: 5];",
        "    if (b[12]) m[48:44] = m[44:40] ^ c[12 +: 5];",
        "    if (b[13]) m[20:16] = m[48:44] + c[13 +: 5];",
    ]
    if rev:
        stmts = list(reversed(stmts))
    return "\n".join([
        "module top(input logic [48:0] a, input logic [15:0] b, input logic [31:0] c, output logic [4:0] z0, z1);",
        "  logic [48:0] m;",
        "  always_comb begin",
        "    m = a;",
        *stmts,
        "  end",
        "  assign z0 = m[16:12];",
        "  assign z1 = m[28:24];",
        "endmodule",
    ]) + "\n"


def _gen_fig8_rings():
    lines = [
        "module top(input logic [60:0] a, input logic [15:0] b, input logic [63:0] c, output logic [4:0] z0, z7, z14);",
        "  logic [60:0] m;",
        "  always_comb begin",
        "    m = a;",
    ]
    for i in range(8):
        nxt = (i + 1) % 8
        op = "^" if i % 2 == 0 else "+"
        lines.append(f"    if (b[{i}]) m[{nxt * 4 + 4}:{nxt * 4}] = m[{i * 4 + 4}:{i * 4}] {op} c[{i} +: 5];")
    r2 = [0, 8, 9, 10, 11, 12, 13, 14]
    for idx_i, u in enumerate(r2):
        v = r2[(idx_i + 1) % 8]
        op = "^" if idx_i % 2 == 0 else "+"
        lines.append(f"    if (b[{8 + idx_i}]) m[{v * 4 + 4}:{v * 4}] = m[{u * 4 + 4}:{u * 4}] {op} c[{8 + idx_i} +: 5];")
    lines.extend([
        "  end",
        "  assign z0 = m[4:0];",
        "  assign z7 = m[32:28];",
        "  assign z14 = m[60:56];",
        "endmodule",
    ])
    return "\n".join(lines) + "\n"


def _gen_ring_with_branch():
    lines = [
        "module top(input logic [44:0] a, input logic [15:0] b, input logic [63:0] c, output logic [4:0] z0, z6, z10);",
        "  logic [44:0] m;",
        "  always_comb begin",
        "    m = a;",
    ]
    for i in range(8):
        nxt = (i + 1) % 8
        op = "^" if i % 2 == 0 else "+"
        lines.append(f"    if (b[{i}]) m[{nxt * 4 + 4}:{nxt * 4}] = m[{i * 4 + 4}:{i * 4}] {op} c[{i} +: 5];")
    lines.extend([
        "    if (b[8]) m[36:32] = m[16:12] + c[8 +: 5];",
        "    if (b[9]) m[40:36] = m[36:32] ^ c[9 +: 5];",
        "    if (b[10]) m[44:40] = m[40:36] + c[10 +: 5];",
        "  end",
        "  assign z0 = m[4:0];",
        "  assign z6 = m[28:24];",
        "  assign z10 = m[44:40];",
        "endmodule",
    ])
    return "\n".join(lines) + "\n"


def _gen_perm_ring15_mix(seed=None):
    stmts = []
    for i in range(15):
        nxt = (i + 1) % 15
        op = "^" if i % 2 == 0 else "+"
        guard = f"if (b[{i}]) " if (i % 3 != 0) else ""
        stmts.append(f"    {guard}m[{nxt * 4} +: 5] = m[{i * 4} +: 5] {op} c[{i} +: 5];")
    if seed is not None:
        random.Random(seed).shuffle(stmts)
    return "\n".join([
        "module top(input logic [60:0] a, input logic [14:0] b, input logic [63:0] c, output logic [4:0] z0, z7);",
        "  logic [60:0] m;",
        "  always_comb begin",
        "    m = a;",
        *stmts,
        "  end",
        "  assign z0 = m[0 +: 5];",
        "  assign z7 = m[28 +: 5];",
        "endmodule",
    ]) + "\n"


def _gen_percell_defaults9():
    lines = [
        "module top(input logic [36:0] a, input logic [8:0] b, input logic [63:0] c, output logic [4:0] z0, z8);",
        "  logic [36:0] m;",
        "  always_comb begin",
    ]
    for i in range(9):
        lines.append(f"    m[{i * 4 + 4}:{i * 4}] = a[{i * 4 + 4}:{i * 4}];")
    ord9 = [0, 4, 8, 3, 7, 2, 6, 1, 5]
    for k in range(8):
        u, v = ord9[k], ord9[k + 1]
        op = "^" if k % 2 == 0 else "+"
        lines.append(f"    if (b[{k}]) m[{v * 4 + 4}:{v * 4}] = m[{u * 4 + 4}:{u * 4}] {op} c[{k} +: 5];")
    lines.extend([
        "  end",
        "  assign z0 = m[4:0];",
        "  assign z8 = m[24:20];",
        "endmodule",
    ])
    return "\n".join(lines) + "\n"


def _gen_iqc(n):
    iw = (n - 1).bit_length()
    return f"""\
typedef struct packed {{logic [0:0] vld; logic [0:0] rdy; logic [5:0] tag;}} e_t;
module top(input logic clk, input logic al, input logic [5:0] at, input logic wv, input logic [5:0] wt, output logic [{iw - 1}:0] gi, output logic gv);
  e_t [{n - 1}:0] q_e; e_t [{n - 1}:0] n_e;
  always_comb begin
    n_e = q_e;
    for (int i = 0; i < {n}; i++) if (wv && n_e[i].vld && n_e[i].tag == wt) n_e[i].rdy = 1'b1;
    gv = 1'b0; gi = '0;
    for (int i = {n - 1}; i >= 0; i--) if (n_e[i].vld && n_e[i].rdy) begin gv = 1'b1; gi = i[{iw - 1}:0]; end
    if (gv) n_e[gi].vld = 1'b0;
    for (int i = 0; i < {n - 1}; i++) if (!n_e[i].vld) begin n_e[i] = n_e[i + 1]; n_e[i + 1].vld = 1'b0; end
    if (al && !n_e[{n - 1}].vld) n_e[{n - 1}] = {{1'b1, 1'b0, at}};
  end
  always_ff @(posedge clk) q_e <= n_e;
endmodule
"""


def _gen_iq_2src(n, mode="brk"):
    iw = (n - 1).bit_length()
    extra_port = f"input logic [{iw - 1}:0] ai, " if mode == "alidx" else ""
    extra_decl = "  logic ad;\n" if mode == "flag" else ""
    if mode == "brk":
        alloc = f"    for (int i = 0; i < {n}; i++) if (al && !n_e[i].vld) begin n_e[i] = {{1'b1, 1'b0, 1'b0, at1, at2}}; break; end"
    elif mode == "alidx":
        alloc = "    if (al && !n_e[ai].vld) n_e[ai] = {1'b1, 1'b0, 1'b0, at1, at2};"
    else:
        alloc = (
            "    ad = 1'b0;\n"
            f"    for (int i = 0; i < {n}; i++) if (al && !ad && !n_e[i].vld) begin n_e[i] = {{1'b1, 1'b0, 1'b0, at1, at2}}; ad = 1'b1; end"
        )
    return f"""\
typedef struct packed {{logic [0:0] vld; logic [0:0] r1; logic [0:0] r2; logic [5:0] t1; logic [5:0] t2;}} e_t;
module top(input logic clk, input logic al, {extra_port}input logic [5:0] at1, at2, input logic wv0, wv1, input logic [5:0] wt0, wt1, output logic [{iw - 1}:0] gi, output logic gv);
  e_t [{n - 1}:0] q_e, n_e;
{extra_decl}  always_comb begin
    n_e = q_e;
    for (int i = 0; i < {n}; i++) begin
      if (n_e[i].vld && ((wv0 && n_e[i].t1 == wt0) || (wv1 && n_e[i].t1 == wt1))) n_e[i].r1 = 1'b1;
      if (n_e[i].vld && ((wv0 && n_e[i].t2 == wt0) || (wv1 && n_e[i].t2 == wt1))) n_e[i].r2 = 1'b1;
    end
    gv = 1'b0; gi = '0;
    for (int i = {n - 1}; i >= 0; i--) if (n_e[i].vld && n_e[i].r1 && n_e[i].r2) begin gv = 1'b1; gi = i[{iw - 1}:0]; end
    if (gv) n_e[gi].vld = 1'b0;
{alloc}
  end
  always_ff @(posedge clk) q_e <= n_e;
endmodule
"""


def _gen_asym_chain(stages):
    lines = [
        "module top(input logic [7:0] a, c, d, input logic [127:0] b, output logic [7:0] y);",
        "  logic [7:0] " + ", ".join(f"w{i}" for i in range(stages + 1)) + ";",
        "  always_comb begin",
        "    w0 = a;",
    ]
    for i in range(1, stages + 1):
        lines.append(f"    if (b[{i % 128}]) w{i} = (w{i - 1} + c) ^ d;")
        lines.append(f"    else w{i} = ((w{i - 1} ^ c) + d) & c;")
    lines.extend(["  end", f"  assign y = w{stages};", "endmodule"])
    return "\n".join(lines) + "\n"


def _gen_ring_uncond(n, stride=4):
    w = n * stride + 5
    lines = [
        f"module top(input logic [{w - 1}:0] a, input logic [4:0] c, output logic [4:0] z0);",
        f"  logic [{w - 1}:0] m;",
        "  always_comb begin",
        "    m = a;",
    ]
    for i in range(n):
        p = (i - 1) % n
        lines.append(f"    m[{i * stride} +: 5] = m[{p * stride} +: 5] ^ c;")
    lines.extend(["  end", "  assign z0 = m[0 +: 5];", "endmodule"])
    return "\n".join(lines) + "\n"


def _run_sv_with_rss(sv_text, timeout_s=30):
    lde_py = os.path.join(SRC, "lde.py")
    with tempfile.TemporaryDirectory(prefix="lde_pr2r29r_") as td:
        fp = os.path.join(td, "design.sv")
        oj = os.path.join(td, "out.json")
        with open(fp, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(sv_text)
        code = (
            "import resource, subprocess, sys; "
            f"r = subprocess.run([sys.executable, '-B', '-W', {_test_util.RESOURCE_WARNING_FILTER!r}, {lde_py!r}, '--top', 'top', '--no-report', "
            f"'--max-paths', '100000', '--format', 'json', '-o', {oj!r}, {fp!r}], "
            "capture_output=True, text=True); "
            "ru = resource.getrusage(resource.RUSAGE_CHILDREN); "
            "print('MAXRSS_KB=' + str(ru.ru_maxrss)); "
            "print('CHILD_CPU_S=' + str(ru.ru_utime + ru.ru_stime)); "
            "sys.exit(r.returncode)"
        )
        env = _test_util._base_fresh_bytecode_env()
        t0 = time.monotonic()
        proc = subprocess.run(
            _test_util.python_cmd_fresh("-c", code),
            capture_output=True,
            text=True,
            timeout=timeout_s,
            env=env,
        )
        wall_dt = time.monotonic() - t0
        rss_lines = [ln for ln in proc.stdout.splitlines() if ln.startswith("MAXRSS_KB=")]
        rss_mb = int(rss_lines[-1].split("=")[1]) / 1024.0 if rss_lines else -1.0
        cpu_lines = [ln for ln in proc.stdout.splitlines() if ln.startswith("CHILD_CPU_S=")]
        dt = float(cpu_lines[-1].split("=")[1]) if cpu_lines else wall_dt
        data = None
        if os.path.exists(oj):
            with open(oj, "r", encoding="utf-8") as fh:
                data = json.load(fh)
        return proc, data, dt, rss_mb


class TestPR2ReviewRound29(unittest.TestCase):
    def test_01_keep90_two_tails_ring_and_c4_invariance(self):
        p0, d0, _ = r27._run_sv_json(SV_K90)
        self.assertEqual(p0.returncode, 0, p0.stderr)
        z2 = r27._ep_comb(d0)["top.z2"]
        self.assertGreaterEqual(z2, 29.4)
        self.assertAlmostEqual(z2, 43.0, places=4)

        sv_2a = SV_K90.replace(
            "output logic [4:0] z2", "output logic [4:0] z1, output logic [4:0] z2"
        ).replace(
            "assign z2 = m[12:8];", "assign z1 = m[20:16];\n  assign z2 = m[12:8];"
        )
        sv_2b = SV_K90.replace(
            "output logic [4:0] z2", "output logic [4:0] z2, output logic [4:0] z1"
        ).replace(
            "assign z2 = m[12:8];", "assign z2 = m[12:8];\n  assign z1 = m[20:16];"
        )
        pa, da, _ = r27._run_sv_json(sv_2a)
        pb, db, _ = r27._run_sv_json(sv_2b)
        self.assertEqual(pa.returncode, 0, pa.stderr)
        self.assertEqual(pb.returncode, 0, pb.stderr)
        ea, eb = r27._ep_comb(da), r27._ep_comb(db)
        self.assertAlmostEqual(ea["top.z2"], z2, places=4)
        self.assertAlmostEqual(eb["top.z2"], z2, places=4)
        self.assertAlmostEqual(ea["top.z1"], eb["top.z1"], places=4)

        pf, df, _ = r27._run_sv_json(_gen_two_tail_unblocked(rev=False))
        pr, dr, _ = r27._run_sv_json(_gen_two_tail_unblocked(rev=True))
        self.assertEqual(pf.returncode, 0, pf.stderr)
        self.assertEqual(pr.returncode, 0, pr.stderr)
        ef, er = r27._ep_comb(df), r27._ep_comb(dr)
        for k in ("top.z0", "top.z1"):
            self.assertAlmostEqual(ef[k], er[k], places=4, msg=(k, "fwd vs rev"))

    def test_02_keep91_uncond_overlapping_row_slices(self):
        for name, sv in (
            ("ps", SV_K91_PS),
            ("unpk", SV_K91_UNPK),
            ("col", SV_K91_COL),
        ):
            p, d, _ = r27._run_sv_json(sv)
            self.assertEqual(p.returncode, 0, (name, p.stderr))
            self.assertAlmostEqual(r27._ep_comb(d)["top.z"], 15.2, places=4, msg=name)

        sv_3sl_rev = SV_K91_3SL.replace(
            "assign z_lo = m[1][0 +: 5];\n  assign z_hi = m[1][6 +: 5];",
            "assign z_hi = m[1][6 +: 5];\n  assign z_lo = m[1][0 +: 5];",
        )
        p3a, d3a, _ = r27._run_sv_json(SV_K91_3SL)
        p3b, d3b, _ = r27._run_sv_json(sv_3sl_rev)
        self.assertEqual(p3a.returncode, 0, p3a.stderr)
        self.assertEqual(p3b.returncode, 0, p3b.stderr)
        for ep in (r27._ep_comb(d3a), r27._ep_comb(d3b)):
            self.assertAlmostEqual(ep["top.z_lo"], 7.6, places=4)
            self.assertAlmostEqual(ep["top.z_hi"], 9.2, places=4)

        p2c, d2c, _ = r27._run_sv_json(SV_K91_2CYC)
        self.assertEqual(p2c.returncode, 0, p2c.stderr)
        self.assertAlmostEqual(r27._ep_comb(d2c)["top.z"], 7.6, places=4)

        for name, gen, exp_y0 in (
            ("dag8", r27._gen_k86_dag, 12.0),
            ("1jj8", r27._gen_k86_1jj, 72.6),
            ("dyn8", r27._gen_k86_dyn_jj, 12.0),
            ("wrap8", r27._gen_k86_wrap, None),
            ("bidir8", r27._gen_k86_bidir, None),
        ):
            p_ps, d_ps, dt_ps = r27._run_sv_json(gen(8, True))
            p_col, d_col, dt_col = r27._run_sv_json(gen(8, False))
            self.assertEqual(p_ps.returncode, 0, (name, "ps", p_ps.stderr))
            self.assertEqual(p_col.returncode, 0, (name, "col", p_col.stderr))
            self.assertLess(dt_ps, 10.0, f"{name} ps took {dt_ps:.2f}s")
            self.assertLess(dt_col, 10.0, f"{name} col took {dt_col:.2f}s")
            ep_ps, ep_col = r27._ep_comb(d_ps), r27._ep_comb(d_col)
            self.assertIn("top.y0", ep_ps, f"{name} +: missing top.y0")
            self.assertIn("top.y0", ep_col, f"{name} : missing top.y0")
            self.assertAlmostEqual(ep_ps["top.y0"], ep_col["top.y0"], places=4, msg=f"{name} +: vs : mismatch")
            if exp_y0 is not None:
                self.assertAlmostEqual(ep_ps["top.y0"], exp_y0, places=4, msg=name)

    def test_03_keep92_branching_rings_and_percell_defaults(self):
        pf8, df8, _ = r27._run_sv_json(_gen_fig8_rings())
        self.assertEqual(pf8.returncode, 0, pf8.stderr)
        e8 = r27._ep_comb(df8)
        self.assertGreaterEqual(e8["top.z0"], 56.5)
        self.assertAlmostEqual(e8["top.z0"], e8["top.z7"], places=4)
        self.assertAlmostEqual(e8["top.z0"], e8["top.z14"], places=4)

        pbr, dbr, _ = r27._run_sv_json(_gen_ring_with_branch())
        self.assertEqual(pbr.returncode, 0, pbr.stderr)
        ebr = r27._ep_comb(dbr)
        self.assertGreaterEqual(ebr["top.z0"], 30.4)
        self.assertGreaterEqual(ebr["top.z6"], 30.4)
        self.assertGreaterEqual(ebr["top.z10"], 44.0)

        pm_f, dm_f, _ = r27._run_sv_json(_gen_perm_ring15_mix(seed=None))
        pm_s, dm_s, _ = r27._run_sv_json(_gen_perm_ring15_mix(seed=17))
        self.assertEqual(pm_f.returncode, 0, pm_f.stderr)
        self.assertEqual(pm_s.returncode, 0, pm_s.stderr)
        em_f, em_s = r27._ep_comb(dm_f), r27._ep_comb(dm_s)
        self.assertGreaterEqual(em_f["top.z0"], 54.8)
        self.assertAlmostEqual(em_f["top.z0"], em_s["top.z0"], places=4)
        self.assertAlmostEqual(em_f["top.z7"], em_s["top.z7"], places=4)

        ppc, dpc, _ = r27._run_sv_json(_gen_percell_defaults9())
        self.assertEqual(ppc.returncode, 0, ppc.stderr)
        self.assertGreaterEqual(r27._ep_comb(dpc)["top.z8"], 44.0)

        pk82, dk82, _ = r27._run_sv_json(r27.SV_K82R_1D)
        prng, drng, _ = r27._run_sv_json(r27.SV_TRUE_RING)
        self.assertEqual(pk82.returncode, 0, pk82.stderr)
        self.assertEqual(prng.returncode, 0, prng.stderr)
        self.assertAlmostEqual(r27._ep_comb(dk82)["top.z0"], 32.0, places=4)
        self.assertAlmostEqual(r27._ep_comb(drng)["top.z0"], 48.0, places=4)

    def test_04_keep93_cpu_and_rss_budgets(self):
        for n, limit_s in ((8, 4.0), (16, 4.5), (32, 8.0)):
            p, d, dt = r27._run_sv_json(_gen_iqc(n), timeout_s=25)
            self.assertEqual(p.returncode, 0, (f"iqc_n{n}", p.stderr))
            self.assertLess(dt, limit_s, f"iqc_n{n} took {dt:.2f}s (limit {limit_s}s)")
            self.assertGreater(r27._ep_comb(d)["top.gi"], 0.0)

        for mode, limit_s in (("brk", 8.0), ("alidx", 8.0), ("flag", 12.0)):
            p, d, dt = r27._run_sv_json(_gen_iq_2src(64, mode=mode), timeout_s=30)
            self.assertEqual(p.returncode, 0, (f"iq64_{mode}", p.stderr))
            self.assertLess(dt, limit_s, f"iq64_{mode} took {dt:.2f}s (limit {limit_s}s)")
            self.assertGreater(r27._ep_comb(d)["top.gi"], 0.0)

        pa, da, dta = r27._run_sv_json(_gen_asym_chain(113), timeout_s=20)
        self.assertEqual(pa.returncode, 0, pa.stderr)
        self.assertLess(dta, 6.0, f"asym_113 took {dta:.2f}s")
        self.assertAlmostEqual(r27._ep_comb(da)["top.y"], 1163.9, places=4)

        for stride in (4, 5):
            proc, d, dt, rss_mb = _run_sv_with_rss(_gen_ring_uncond(1024, stride), timeout_s=30)
            self.assertEqual(proc.returncode, 0, (f"ring1024_s{stride}", proc.stderr))
            self.assertLess(dt, 15.0, f"ring1024_s{stride} took {dt:.2f}s")
            self.assertGreater(rss_mb, 0.0, f"ring1024_s{stride} failed to read RSS")
            self.assertLess(rss_mb, 512.0, f"ring1024_s{stride} RSS {rss_mb:.1f} MB >= 512 MB")
            self.assertAlmostEqual(r27._ep_comb(d)["top.z0"], 1638.4, places=4)

    def test_05_cross_mode_equivalence(self):
        cases = (
            ("k90", SV_K90),
            ("k91_ps", SV_K91_PS),
            ("k91_3sl", SV_K91_3SL),
            ("k91_2cyc", SV_K91_2CYC),
            ("iqc_n8", _gen_iqc(8)),
            ("iq16_brk", _gen_iq_2src(16, mode="brk")),
            ("iq16_flag", _gen_iq_2src(16, mode="flag")),
            ("asym_12", _gen_asym_chain(12)),
        )
        for name, sv in cases:
            p1, d1, _ = r27._run_sv_json(sv, env_extra={"PYTHONHASHSEED": "1"})
            p0, d0, _ = r27._run_sv_json(sv, env_extra={"LDE_O1_MEMO": "0"})
            pm, dm, _ = r27._run_sv_json(sv, env_extra={"LDE_W27_AGREE": "1", "LDE_M3_SHADOW": "1"})
            pw, dw, _ = r27._run_sv_json(sv, extra_args=("--workers", "2"))
            ps, ds, _ = r27._run_sv_json(sv, env_extra={"PYTHONHASHSEED": "7"})
            (pc1, dc1), (pc2, dc2) = r27._run_sv_cache(sv)
            for tag, pr in (
                ("base", p1), ("o1=0", p0), ("m3", pm),
                ("w2", pw), ("seed7", ps), ("cache1", pc1), ("cache2", pc2),
            ):
                self.assertEqual(pr.returncode, 0, (name, tag, pr.stderr))
            base_ep = r27._ep_comb(d1)
            self.assertEqual(base_ep, r27._ep_comb(d0), f"{name} O1=0 mismatch")
            self.assertEqual(base_ep, r27._ep_comb(dm), f"{name} W27+M3 mismatch")
            self.assertEqual(base_ep, r27._ep_comb(dw), f"{name} workers=2 mismatch")
            self.assertEqual(base_ep, r27._ep_comb(ds), f"{name} PYTHONHASHSEED=7 mismatch")
            self.assertEqual(base_ep, r27._ep_comb(dc1), f"{name} cache1 mismatch")
            self.assertEqual(base_ep, r27._ep_comb(dc2), f"{name} cache2 mismatch")
            m3_log = pm.stdout + "\n" + pm.stderr
            bad_m3 = [
                ln for ln in m3_log.splitlines()
                if "M3-SHADOW" in ln and "status=" in ln and (
                    "reconcile=OK" not in ln
                    or ("col=B " in ln and "sound=yes" not in ln)
                    or ("col=AE " in ln and "sound=yes" not in ln)
                )
            ]
            self.assertEqual(bad_m3, [], f"{name} bad M3-SHADOW lines: {bad_m3}")

        pa1, da1, _ = r27._run_sv_json(_gen_asym_chain(113))
        paw, daw, _ = r27._run_sv_json(_gen_asym_chain(113), extra_args=("--workers", "2"))
        pas, das, _ = r27._run_sv_json(_gen_asym_chain(113), env_extra={"PYTHONHASHSEED": "7"})
        for tag, pr in (("base", pa1), ("w2", paw), ("seed7", pas)):
            self.assertEqual(pr.returncode, 0, ("asym_113", tag, pr.stderr))
        self.assertEqual(r27._ep_comb(da1), r27._ep_comb(daw), "asym_113 workers=2 mismatch")
        self.assertEqual(r27._ep_comb(da1), r27._ep_comb(das), "asym_113 PYTHONHASHSEED=7 mismatch")

    def test_06_verifier_r1_regressions(self):
        import copy
        if SRC not in sys.path:
            sys.path.insert(0, SRC)
        import delay_calc
        import fo4_state

        def _id(nm):
            return {"kind": "IdentifierName", "identifier": {"kind": "Identifier", "text": nm}}

        def _bin(k, op, left, right):
            return {"kind": k, "operatorToken": {"kind": "Op", "text": op}, "left": left, "right": right}

        saved_d = fo4_state._DELAY_MAX_DEPTH
        saved_svcs = (
            delay_calc._is_parameter_name,
            delay_calc.get_bit_width_from_elaborator,
            delay_calc._lazy_splice_for,
            delay_calc._inst_params_svc,
        )
        try:
            # 1. Depth-span soundness (cross-call and intra-terminal diamond at _DELAY_MAX_DEPTH=10).
            fo4_state.reset_global_state()
            fo4_state._DELAY_MAX_DEPTH = 10
            delay_calc.set_elab_services(lambda *a, **k: False, lambda em, nm: 8, lambda *a, **k: None)
            sigs = {"top.a": None, **{f"top.b{i}": None for i in range(6)}, **{f"top.c{i}": None for i in range(6)}}

            def _alt_chain(length):
                cur = _id("top.a")
                for i in range(length):
                    if i % 2 == 0:
                        cur = _bin("BinaryAndExpression", "&", cur, _id(f"top.b{i}"))
                    else:
                        cur = _bin("BinaryOrExpression", "|", cur, _id(f"top.b{i}"))
                return cur

            def _eval_trunc(node, ctx):
                fo4_state._TAINT_STACK.append([set(), set(), False, 0])
                try:
                    rv = delay_calc.calculate_tree_delay(node, ctx, _depth=0)
                    return rv[0], [s.get("operator") for s in rv[1]], fo4_state._TAINT_STACK[-1][2]
                finally:
                    fo4_state._TAINT_STACK.pop()

            n = _alt_chain(6)
            ctx = delay_calc.RunCtx(sigs, {}, delay_calc.DepSet(), set(), {})
            _eval_trunc(n, ctx)
            w = n
            for i in range(6):
                if i % 2 == 0:
                    w = _bin("BinaryOrExpression", "|", w, _id(f"top.c{i}"))
                else:
                    w = _bin("BinaryAndExpression", "&", w, _id(f"top.c{i}"))
            dc, ops_c, tr_c = _eval_trunc(w, ctx)
            ctxf = delay_calc.RunCtx(sigs, {}, delay_calc.DepSet(), set(), {})
            df, ops_f, tr_f = _eval_trunc(w, ctxf)
            self.assertAlmostEqual(dc, df, places=4)
            self.assertTrue(tr_c and tr_f, (tr_c, tr_f, ops_c, ops_f))
            self.assertIn("DEPTH_LIMIT", ops_c, ops_c)
            self.assertIn("DEPTH_LIMIT", ops_f, ops_f)

            fo4_state.reset_global_state()
            fo4_state._DELAY_MAX_DEPTH = 10
            delay_calc.set_elab_services(lambda *a, **k: False, lambda em, nm: 8, lambda *a, **k: None)
            sub = _alt_chain(6)
            deep_sub = sub
            for i in range(5):
                if i % 2 == 0:
                    deep_sub = _bin("BinaryOrExpression", "|", deep_sub, _id(f"top.c{i}"))
                else:
                    deep_sub = _bin("BinaryAndExpression", "&", deep_sub, _id(f"top.c{i}"))
            diam = _bin("BinaryOrExpression", "|", sub, deep_sub)
            ctx1 = delay_calc.RunCtx(sigs, {}, delay_calc.DepSet(), set(), {})
            dd1, _, tr1 = _eval_trunc(diam, ctx1)
            diam_ns = _bin("BinaryOrExpression", "|", copy.deepcopy(sub), copy.deepcopy(deep_sub))
            ctx2 = delay_calc.RunCtx(sigs, {}, delay_calc.DepSet(), set(), {})
            dd2, _, tr2 = _eval_trunc(diam_ns, ctx2)
            self.assertAlmostEqual(dd1, dd2, places=4)
            self.assertEqual(tr1, tr2)
            self.assertTrue(tr1)

            # 3. _dot_hit must not be gated by _wire_is_blocked.
            fo4_state.reset_global_state()
            gmap3 = {
                "top.m[0]": _id("top.a"),
                "top.m[1]": _id("top.w.f"),
                "top.w": _bin("BinaryXorExpression", "^", _id("top.m[0]"), _id("top.c")),
            }
            ctx3 = delay_calc.RunCtx(gmap3, {}, delay_calc.DepSet(), set(), {})
            dp3, _, _ = delay_calc._scc_direct_dep_graph(
                ctx3, frozenset(("top.m[0]", "top.m[1]")), ("top.m[0]", "top.m[1]"),
                frozenset(), gmap3, outer_blocked=frozenset(("top.w",)),
            )
            self.assertEqual(dp3["top.m[1]"], {"top.m[0]"})

            # 4. _in_comp_or_field_alias must only strip pure non-alias struct fields.
            fo4_state.reset_global_state()
            gmap4 = {
                "top.n_e[0]": {"kind": "ArtificialMux", "branches": []},
                "top.p_e[0]": {"kind": "PortCrossing", "expr": _id("top.ext_arr[0]")},
                "top.a_e[0]": _id("top.other_arr[0]"),
            }
            comp4 = frozenset(gmap4.keys())
            ctx4 = delay_calc.RunCtx(gmap4, {}, delay_calc.DepSet(), set(), {})
            self.assertTrue(delay_calc._in_comp_or_field_alias("top.n_e[0].vld", comp4, gmap4, ctx4))
            self.assertFalse(delay_calc._in_comp_or_field_alias("top.n_e[0].t1[3:0]", comp4, gmap4, ctx4))
            self.assertFalse(delay_calc._in_comp_or_field_alias("top.p_e[0].vld", comp4, gmap4, ctx4))
            self.assertFalse(delay_calc._in_comp_or_field_alias("top.a_e[0].vld", comp4, gmap4, ctx4))
            fo4_state._STRUCT_MEMBER_CHILDREN["top.n_e[0].sub"] = ["top.n_e[0].sub.x"]
            self.assertFalse(delay_calc._in_comp_or_field_alias("top.n_e[0].sub", comp4, gmap4, ctx4))
        finally:
            fo4_state._DELAY_MAX_DEPTH = saved_d
            delay_calc._is_parameter_name, delay_calc.get_bit_width_from_elaborator, delay_calc._lazy_splice_for, delay_calc._inst_params_svc = saved_svcs
            fo4_state.reset_global_state()

        # 2. Acyclic dir_preds dense SCC with optional-write sibling edges.
        sv_acyc_in_comp = """\
module top(input logic [79:0] a, input logic [15:0] b, input logic [4:0] c, output logic [4:0] z_ov);
  logic [79:0] m;
  always_comb begin
    if (b[0]) m[8:4]   = 5'd1;
    if (b[1]) m[12:8]  = m[20:16] + m[28:24] + c;
    if (b[2]) m[20:16] = m[28:24] + c;
    if (b[3]) m[28:24] = m[36:32] + c;
    if (b[4]) m[36:32] = m[44:40] + c;
    if (b[5]) m[44:40] = m[52:48] + c;
    if (b[6]) m[52:48] = m[60:56] + c;
    if (b[7]) m[60:56] = {2'b0, m[7:5]} + c;
    if (b[8]) m[4:0]   = m[12:8]  ^ c;
    if (b[9])  m[24:20] = 5'd1;
    if (b[10]) m[32:28] = 5'd1;
    if (b[11]) m[40:36] = 5'd1;
    if (b[12]) m[48:44] = 5'd1;
    if (b[13]) m[56:52] = 5'd1;
    if (b[14]) m[64:60] = 5'd1;
  end
  assign z_ov = m[8:4];
endmodule
"""
        # 5. KEEP-91 + KEEP-80 mixed uncond+cond overlapping row-slice ancestor guard.
        sv_k91_k80 = """\
module top(input logic [7:0] a, b, c, input logic en, input logic jdx, input logic [7:0] q [0:1], output logic [4:0] z_lo, output logic [7:0] y0);
  logic [7:0] m [0:1];
  always_comb begin
    m[0] = q[0];
    m[1] = q[1];
    m[0][0 +: 5] = a[4:0] + b[4:0];
    if (en) m[0][3 +: 5] = m[0][0 +: 5] + c[4:0];
  end
  assign z_lo = m[0][0 +: 5];
  assign y0 = m[jdx];
endmodule
"""
        for name, sv, checks in (
            ("sv_acyc_in_comp", sv_acyc_in_comp, lambda ep: self.assertAlmostEqual(ep["top.z_ov"], 47.2, places=4)),
            ("sv_k91_k80", sv_k91_k80, lambda ep: self.assertLess(ep["top.y0"], 20.0, ep)),
        ):
            p1, d1, _ = r27._run_sv_json(sv)
            p0, d0, _ = r27._run_sv_json(sv, env_extra={"LDE_O1_MEMO": "0"})
            pm, dm, _ = r27._run_sv_json(sv, env_extra={"LDE_W27_AGREE": "1", "LDE_M3_SHADOW": "1"})
            for tag, pr in (("base", p1), ("o1=0", p0), ("m3", pm)):
                self.assertEqual(pr.returncode, 0, (name, tag, pr.stderr))
            e1 = r27._ep_comb(d1)
            checks(e1)
            self.assertEqual(e1, r27._ep_comb(d0), f"{name} O1=0 mismatch")
            self.assertEqual(e1, r27._ep_comb(dm), f"{name} W27+M3 mismatch")
            m3_log = pm.stdout + "\n" + pm.stderr
            bad_m3 = [
                ln for ln in m3_log.splitlines()
                if "M3-SHADOW" in ln and "status=" in ln and (
                    "reconcile=OK" not in ln
                    or ("col=B " in ln and "sound=yes" not in ln)
                    or ("col=AE " in ln and "sound=yes" not in ln)
                )
            ]
            self.assertEqual(bad_m3, [], f"{name} bad M3-SHADOW lines: {bad_m3}")

    def test_07_verifier_r2_regressions(self):
        if SRC not in sys.path:
            sys.path.insert(0, SRC)
        import delay_calc
        import fo4_state

        def _id(nm):
            return {"kind": "IdentifierName", "identifier": {"kind": "Identifier", "text": nm}}

        def _bin(k, op, left, right):
            return {"kind": k, "operatorToken": {"kind": "Op", "text": op}, "left": left, "right": right}

        def _lit(val):
            return {"kind": "IntegerLiteralExpression", "literal": {"kind": "IntegerLiteral", "text": str(val)}}

        def _par(expr):
            return {"kind": "ParenthesizedExpression", "expression": expr}

        saved_o1 = fo4_state._O1_MEMO_ON[0]
        saved_r3 = delay_calc._r3_width_fallback
        saved_svcs = (
            delay_calc._is_parameter_name,
            delay_calc.get_bit_width_from_elaborator,
            delay_calc._lazy_splice_for,
            delay_calc._inst_params_svc,
        )
        try:
            # R2-1a: _pass_dag must keep ssa_frame_seq monotonic across SCC members sharing a template result.
            def _run_1a(o1_on):
                fo4_state.reset_global_state()
                fo4_state._O1_MEMO_ON[0] = o1_on
                delay_calc.set_elab_services(lambda *a, **k: False, lambda em, nm: 8, lambda *a, **k: None)
                tpl_res = _bin("BinaryXorExpression", "^", {"kind": "ArtificialSsaSlot", "slot_tag": {"text": "x"}}, _id("top.c"))
                slow_expr = _bin("BinaryAddExpression", "+", _bin("BinaryAddExpression", "+", _id("top.a"), _id("top.b")), _id("top.c"))
                sg_fast = {"kind": "ArtificialSeqGraph", "bindings": [{"slot_tag": {"text": "x"}, "expr": _id("top.a")}], "result": tpl_res}
                sg_slow = {"kind": "ArtificialSeqGraph", "bindings": [{"slot_tag": {"text": "x"}, "expr": slow_expr}], "result": tpl_res}
                gmap = {
                    "top.m[3:0]": sg_fast,
                    "top.m[7:4]": sg_slow,
                    "top.m[11:8]": _bin("BinaryXorExpression", "^", _id("top.m[7:4]"), _id("top.c")),
                    "top.m[15:12]": _bin("BinaryXorExpression", "^", _id("top.m[11:8]"), _id("top.c")),
                }
                comp = frozenset(gmap.keys())
                ctx = delay_calc.RunCtx(gmap, {}, delay_calc.DepSet(), set(), {})
                ctx.opt_scc_map = ({k: "T0" for k in comp}, {}, {"T0": (comp, 0xF)}, {}, None)
                res = delay_calc._solve_dense_scc(ctx, "T0", frozenset(), start_depth=1)
                return {k: round(v[0], 4) for k, v in res[0].items()}

            r1a_1 = _run_1a(True)
            r1a_0 = _run_1a(False)
            self.assertEqual(r1a_1, r1a_0)
            self.assertAlmostEqual(r1a_1["top.m[7:4]"], 9.6, places=4)

            # R2-1b: _pass_dag must skip bare and parenthesized RHS shift roots (context-determined _W4_LHS width).
            lit_1b1 = {"kind": "IntegerVectorExpression", "size": {"text": "1"}, "base": {"text": "'b"}, "value": {"text": "1"}}
            delay_calc._r3_width_fallback = lambda lhs, site: (
                (4, "t") if "m[3:0]" in lhs else ((32, "t") if "m[35:4]" in lhs else (0, "n"))
            )
            for wrap_paren in (False, True):
                def _run_1b(o1_on):
                    fo4_state.reset_global_state()
                    fo4_state._O1_MEMO_ON[0] = o1_on
                    delay_calc.set_elab_services(
                        lambda *a, **k: False, lambda em, nm: 5 if "amt" in nm else 8, lambda *a, **k: None,
                    )
                    sh = _bin("BinaryLeftShiftExpression", "<<", lit_1b1, _id("top.amt"))
                    if wrap_paren:
                        sh = _par(_par(sh))
                    gmap = {
                        "top.m[3:0]": sh,
                        "top.m[35:4]": sh,
                        "top.m[39:36]": _bin("BinaryXorExpression", "^", _id("top.m[35:4]"), _id("top.c")),
                    }
                    comp = frozenset(gmap.keys())
                    ctx = delay_calc.RunCtx(gmap, {}, delay_calc.DepSet(), set(), {})
                    ctx.opt_scc_map = ({k: "T0" for k in comp}, {}, {"T0": (comp, 0x7)}, {}, None)
                    res = delay_calc._solve_dense_scc(ctx, "T0", frozenset(), start_depth=1)
                    return {k: round(v[0], 4) for k, v in res[0].items()}

                r1b_1 = _run_1b(True)
                r1b_0 = _run_1b(False)
                self.assertEqual(r1b_1, r1b_0, f"paren={wrap_paren}")
                self.assertGreater(r1b_1["top.m[35:4]"], r1b_1["top.m[3:0]"], f"paren={wrap_paren}")
                self.assertAlmostEqual(r1b_1["top.m[35:4]"], 8.5, places=4)
                self.assertAlmostEqual(r1b_1["top.m[3:0]"], 6.1, places=4)

            delay_calc._r3_width_fallback = saved_r3

            # R2-2: Whole-array const-init base read in a 64-element dense SCC.
            fo4_state.reset_global_state()
            delay_calc.set_elab_services(lambda *a, **k: False, lambda em, nm: 5, lambda *a, **k: None)
            gmap2 = {"top.q": _lit("'0")}
            for i in range(32):
                lo = 4 * i
                hi = lo + 4
                if i == 0:
                    gmap2[f"top.m[{hi}:{lo}]"] = _bin("BinaryXorExpression", "^", _id("top.q"), _id("top.c"))
                    gmap2[f"top.q[{hi}:{lo}]"] = _bin("BinaryXorExpression", "^", _id("top.m[128:124]"), _id("top.c"))
                else:
                    plo = 4 * (i - 1)
                    phi = plo + 4
                    gmap2[f"top.m[{hi}:{lo}]"] = _bin("BinaryXorExpression", "^", _id(f"top.m[{phi}:{plo}]"), _id("top.c"))
                    gmap2[f"top.q[{hi}:{lo}]"] = _bin("BinaryXorExpression", "^", _id(f"top.q[{phi}:{plo}]"), _id("top.c"))
            fo4_state._ARRAY_BASE_INDEX["top.m["] = sorted(k for k in gmap2 if k.startswith("top.m["))
            fo4_state._ARRAY_BASE_INDEX["top.q["] = sorted(k for k in gmap2 if k.startswith("top.q["))
            comp2 = frozenset(fo4_state._ARRAY_BASE_INDEX["top.m["] + fo4_state._ARRAY_BASE_INDEX["top.q["])
            ctx2 = delay_calc.RunCtx(gmap2, {}, delay_calc.DepSet(), set(), {})
            ctx2.opt_scc_map = ({k: "T0" for k in comp2}, {}, {"T0": (comp2, (1 << len(comp2)) - 1)}, {}, None)
            dp2, _, _ = delay_calc._scc_direct_dep_graph(ctx2, comp2, tuple(sorted(comp2)), frozenset(), gmap2)
            self.assertEqual(len(dp2["top.m[4:0]"]), 32)
            res2 = delay_calc._solve_dense_scc(ctx2, "T0", frozenset(), start_depth=1)
            self.assertGreaterEqual(res2[0]["top.m[4:0]"][0], 100.0)
            self.assertAlmostEqual(res2[0]["top.m[4:0]"][0], 102.4, places=4)

            # R2-3: _in_comp_or_field_alias must reject external sym_alias, dot_map, opt-write, and overlapping sibling paths.
            fo4_state.reset_global_state()
            gmap3 = {
                "top.n_e[0]": {"kind": "ArtificialMux", "branches": []},
                "top.n_e[P].vld": _id("top.a"),
                "top.n_e[0].sub.x": _id("top.a"),
            }
            fo4_state._ARRAY_BASE_INDEX["top.n_e["] = ["top.n_e[0]", "top.n_e[0].sub.x"]
            fo4_state._ARRAY_SYM_INDEX["top.n_e["] = ["top.n_e[P].vld"]
            comp3 = frozenset(("top.n_e[0]",))
            ctx3 = delay_calc.RunCtx(gmap3, {}, delay_calc.DepSet(), set(), {})
            self.assertFalse(delay_calc._in_comp_or_field_alias("top.n_e[0].vld", comp3, gmap3, ctx3))
            self.assertFalse(delay_calc._in_comp_or_field_alias("top.n_e[0].sub", comp3, gmap3, ctx3))
            self.assertTrue(
                delay_calc._in_comp_or_field_alias("top.n_e[0].vld", comp3 | {"top.n_e[P].vld"}, gmap3, ctx3)
            )

            fo4_state.reset_global_state()
            gmap3b = {
                "top.n_e[0]": {"kind": "ArtificialMux", "branches": []},
                "top.n_e[1]": _id("top.a"),
            }
            fo4_state._ARRAY_BASE_INDEX["top.n_e["] = ["top.n_e[0]", "top.n_e[1]"]
            ctx3b = delay_calc.RunCtx(gmap3b, {}, delay_calc.DepSet(), set(), {})
            self.assertTrue(delay_calc._in_comp_or_field_alias("top.n_e[0].vld", frozenset(("top.n_e[0]",)), gmap3b, ctx3b))
            fo4_state._OPTIONAL_WRITE_KEYS.add("top.n_e[0].vld")
            self.assertFalse(delay_calc._in_comp_or_field_alias("top.n_e[0].vld", frozenset(("top.n_e[0]",)), gmap3b, ctx3b))

            fo4_state.reset_global_state()
            gmap3c = {
                "top.n_e[0]": {"kind": "ArtificialMux", "branches": []},
                "top.n_e[0][0:0]": _id("top.a"),
            }
            fo4_state._ARRAY_BASE_INDEX["top.n_e["] = ["top.n_e[0]", "top.n_e[0][0:0]"]
            ctx3c = delay_calc.RunCtx(gmap3c, {}, delay_calc.DepSet(), set(), {})
            self.assertFalse(delay_calc._in_comp_or_field_alias("top.n_e[0].vld", frozenset(("top.n_e[0]",)), gmap3c, ctx3c))
            gmap3d = {
                "top.m[3:0]": {"kind": "ArtificialMux", "branches": []},
                "top.m[5:2]": _id("top.a"),
            }
            fo4_state._ARRAY_BASE_INDEX["top.m["] = ["top.m[3:0]", "top.m[5:2]"]
            ctx3d = delay_calc.RunCtx(gmap3d, {}, delay_calc.DepSet(), set(), {})
            self.assertFalse(delay_calc._in_comp_or_field_alias("top.m[3:0].vld", frozenset(("top.m[3:0]",)), gmap3d, ctx3d))
        finally:
            fo4_state._O1_MEMO_ON[0] = saved_o1
            delay_calc._r3_width_fallback = saved_r3
            delay_calc._is_parameter_name, delay_calc.get_bit_width_from_elaborator, delay_calc._lazy_splice_for, delay_calc._inst_params_svc = saved_svcs
            fo4_state.reset_global_state()


if __name__ == "__main__":
    unittest.main()
