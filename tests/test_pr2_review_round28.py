#!/usr/bin/env python3
"""PR #2 Round 28 review regression suite (KEEP-87, KEEP-88, KEEP-89)."""

import os
import random
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TESTS = os.path.join(ROOT, "tests")
if TESTS not in sys.path:
    sys.path.insert(0, TESTS)

import test_pr2_review_round27 as r27

SV_K88 = """\
module top(input logic [36:0] a, input logic [7:0] b, input logic [31:0] c, output logic [4:0] z1, z2);
  logic [36:0] m;
  always_comb begin
    m = a;
    if (b[0]) m[8  +: 5] = m[0  +: 5] ^ c[4:0];
    if (b[1]) m[16 +: 5] = m[8  +: 5] + c[5:1];
    if (b[2]) m[24 +: 5] = m[16 +: 5] ^ c[6:2];
    if (b[3]) m[32 +: 5] = m[24 +: 5] + c[7:3];
    if (b[4]) m[4  +: 5] = m[32 +: 5] ^ c[8:4];
    if (b[5]) m[12 +: 5] = m[4  +: 5] + c[9:5];
    if (b[6]) m[20 +: 5] = m[12 +: 5] ^ c[10:6];
    if (b[7]) m[28 +: 5] = m[20 +: 5] + c[11:7];
  end
  assign z1 = m[24 +: 5];
  assign z2 = m[28 +: 5];
endmodule
"""

SV_K88_MINUS = """\
module top(input logic [36:0] a, input logic [7:0] b, input logic [31:0] c, output logic [4:0] z1, z2);
  logic [36:0] m;
  always_comb begin
    m = a;
    if (b[0]) m[12 -: 5] = m[4  -: 5] ^ c[4:0];
    if (b[1]) m[20 -: 5] = m[12 -: 5] + c[5:1];
    if (b[2]) m[28 -: 5] = m[20 -: 5] ^ c[6:2];
    if (b[3]) m[36 -: 5] = m[28 -: 5] + c[7:3];
    if (b[4]) m[8  -: 5] = m[36 -: 5] ^ c[8:4];
    if (b[5]) m[16 -: 5] = m[8  -: 5] + c[9:5];
    if (b[6]) m[24 -: 5] = m[16 -: 5] ^ c[10:6];
    if (b[7]) m[32 -: 5] = m[24 -: 5] + c[11:7];
  end
  assign z1 = m[28 -: 5];
  assign z2 = m[32 -: 5];
endmodule
"""

SV_K89 = """\
module top(input logic clk, input logic [48:0] a, input logic [31:0] b, c, d, e, input logic [1:0] idx, input logic [2:0] jj, input logic [7:0] q [0:15], output logic [4:0] z0, output logic [4:0] z1, output logic [4:0] z2, output logic [48:0] y);
  logic [48:0] m;
  always_comb begin
    m = a;
    m[44:40] = m[48:44] ^ c[0 +: 5];
    m[40:36] = m[44:40] + c[1 +: 5];
    m[36:32] = m[40:36] ^ c[2 +: 5];
    m[32:28] = m[36:32] + c[3 +: 5];
    m[4:0] = m[32:28] ^ c[4 +: 5];
    if (b[5]) m[8:4] = m[4:0] + c[5 +: 5];
    if (b[6]) m[12:8] = m[8:4] ^ c[6 +: 5];
    m[16:12] = m[12:8] + c[7 +: 5];
    m[20:16] = m[16:12] ^ c[8 +: 5];
    m[24:20] = m[20:16] + c[9 +: 5];
    if (b[10]) m[28:24] = m[24:20] ^ c[10 +: 5];
    if (b[11]) m[32:28] = m[28:24] + c[11 +: 5];
  end
  assign z0 = m[4:0];
  assign z1 = m[28:24];
  assign z2 = m[48:44];
  assign y = m;
endmodule
"""


def _rev_always_comb(sv_text, start_line, end_line):
    lines = sv_text.splitlines()
    stmts = lines[start_line:end_line]
    return "\n".join(lines[:start_line] + list(reversed(stmts)) + lines[end_line:]) + "\n"


def _gen_strided_all_out(n_cells, stride, use_minus=False, ops=("^", "+"), seed=None):
    step, width = 4, 5
    max_bit = (n_cells - 1) * step + width - 1
    outs = ", ".join(f"output logic [{width - 1}:0] z{i}" for i in range(n_cells))
    lines = [
        f"module top(input logic [{max_bit}:0] a, input logic [{n_cells - 1}:0] b, input logic [63:0] c, {outs});",
        f"  logic [{max_bit}:0] m;",
        "  always_comb begin",
        "    m = a;",
    ]
    order = [(k * stride) % n_cells for k in range(n_cells)]
    stmts = []
    for i in range(n_cells - 1):
        s_pos = order[i] * step
        d_pos = order[i + 1] * step
        op = ops[i % len(ops)]
        if use_minus:
            stmts.append(f"    if (b[{i}]) m[{d_pos + width - 1} -: {width}] = m[{s_pos + width - 1} -: {width}] {op} c[{i % 40} +: {width}];")
        else:
            stmts.append(f"    if (b[{i}]) m[{d_pos} +: {width}] = m[{s_pos} +: {width}] {op} c[{i % 40} +: {width}];")
    if seed is not None:
        rng = random.Random(seed)
        rng.shuffle(stmts)
    lines.extend(stmts)
    lines.append("  end")
    for i in range(n_cells):
        pos = order[i] * step
        if use_minus:
            lines.append(f"  assign z{i} = m[{pos + width - 1} -: {width}];")
        else:
            lines.append(f"  assign z{i} = m[{pos} +: {width}];")
    lines.append("endmodule")
    return "\n".join(lines) + "\n"


def _gen_strided_chain(n_cells, stride, ops=("^", "+")):
    step, width = 4, 5
    max_bit = (n_cells - 1) * step + width - 1
    n_writes = n_cells - 1
    lines = [
        f"module top(input logic [{max_bit}:0] a, input logic [{n_writes - 1}:0] b, input logic [63:0] c, output logic [{width - 1}:0] z0, z1, z_last);",
        f"  logic [{max_bit}:0] m;",
        "  always_comb begin",
        "    m = a;",
    ]
    order = [(k * stride) % n_cells for k in range(n_cells)]
    for i in range(n_writes):
        s_pos = order[i] * step
        d_pos = order[i + 1] * step
        op = ops[i % len(ops)]
        lines.append(f"    if (b[{i}]) m[{d_pos} +: {width}] = m[{s_pos} +: {width}] {op} c[{i % 40} +: {width}];")
    lines.append("  end")
    lines.append(f"  assign z0 = m[{order[0] * step} +: {width}];")
    lines.append(f"  assign z1 = m[{order[n_cells // 2] * step} +: {width}];")
    lines.append(f"  assign z_last = m[{order[-1] * step} +: {width}];")
    lines.append("endmodule")
    return "\n".join(lines) + "\n"


def _gen_chain_to_ring(ring_len, chain_len=4, rev=False, inline_heavy=False):
    total = ring_len + chain_len + 1
    max_bit = total * 4
    lines = [
        f"module top(input logic [{max_bit}:0] a, input logic [31:0] b, c, d, output logic [4:0] z0, z_end);",
        f"  logic [{max_bit}:0] m;",
        "  always_comb begin",
        "    m = a;",
    ]
    stmts = []
    if not inline_heavy:
        for i in range(chain_len):
            src = (total - 1 - i) * 4
            dst = (total - 2 - i) * 4
            op = "^" if i % 2 == 0 else "+"
            stmts.append(f"    m[{dst + 4}:{dst}] = m[{src + 4}:{src}] {op} c[{i % 20} +: 5];")
    else:
        dst = (ring_len - 1) * 4
        stmts.append(f"    m[{dst + 4}:{dst}] = (a[7:0] * d[7:0]) + (c[7:0] * d[15:8]);")
    for i in range(ring_len):
        src_idx = (ring_len - 1) if i == 0 else (i - 1)
        dst_idx = i
        op = "^" if i % 2 == 0 else "+"
        cond = f"if (b[{i % 32}]) " if (i % 2 == 1 or i == ring_len - 1) else ""
        stmts.append(f"    {cond}m[{dst_idx * 4 + 4}:{dst_idx * 4}] = m[{src_idx * 4 + 4}:{src_idx * 4}] {op} c[{(i + chain_len) % 20} +: 5];")
    if rev:
        stmts = list(reversed(stmts))
    lines.extend(stmts)
    lines.append("  end")
    lines.append("  assign z0 = m[4:0];")
    lines.append(f"  assign z_end = m[{(ring_len - 2) * 4 + 4}:{(ring_len - 2) * 4}];")
    lines.append("endmodule")
    return "\n".join(lines) + "\n"


def _gen_mixed_wire_ring(rev=False):
    stmts = [
        "    m[4:0]   = w_mix ^ c[4:0];",
        "    if (b[0]) m[8:4]   = m[4:0]   + c[5:1];",
        "    if (b[1]) m[12:8]  = m[8:4]   ^ c[6:2];",
        "    m[16:12] = m[12:8]  + c[7:3];",
        "    m[20:16] = m[16:12] ^ c[8:4];",
        "    if (b[2]) m[24:20] = m[20:16] + c[9:5];",
        "    if (b[3]) m[28:24] = m[24:20] ^ c[10:6];",
    ]
    if rev:
        stmts = list(reversed(stmts))
    return (
        "module top(input logic [31:0] a, b, c, d, output logic [4:0] z_end);\n"
        "  logic [31:0] m;\n"
        "  logic [4:0] ext_c, w_mix;\n"
        "  assign ext_c = ((a[4:0] + c[4:0]) ^ d[4:0]) + d[9:5];\n"
        "  assign w_mix = b[7] ? m[28:24] : ext_c;\n"
        "  always_comb begin\n"
        "    m = a;\n"
        + "\n".join(stmts) + "\n"
        "  end\n"
        "  assign z_end = m[24:20];\n"
        "endmodule\n"
    )


def _gen_hub_multiplier_ring(rev=False):
    stmts = [
        "    if (b[0]) m[4:0]   = m[28:24] ^ c[4:0];",
        "    if (b[1]) m[8:4]   = m[4:0]   + c[5:1];",
        "    if (b[2]) m[12:8]  = m[8:4]   ^ c[6:2];",
        "    if (b[3]) m[16:12] = m[12:8]  + c[7:3];",
        "    if (b[4]) m[20:16] = m[16:12] ^ c[8:4];",
        "    if (b[5]) m[24:20] = m[20:16] + c[9:5];",
        "    if (b[6]) m[28:24] = (m[24:20] ^ m[4:0] ^ m[12:8]) + (a[7:0] * d[7:0]);",
    ]
    if rev:
        stmts = list(reversed(stmts))
    return (
        "module top(input logic [31:0] a, b, c, d, output logic [4:0] z0, z_hub);\n"
        "  logic [31:0] m;\n"
        "  always_comb begin\n"
        "    m = a;\n"
        + "\n".join(stmts) + "\n"
        "  end\n"
        "  assign z0 = m[4:0];\n"
        "  assign z_hub = m[24:20];\n"
        "endmodule\n"
    )


def _gen_big_ps(n, is_ring=True):
    max_bit = n * 4
    lines = [
        f"module top(input logic [{max_bit}:0] a, input logic [{n - 1}:0] b, input logic [4:0] c, output logic [4:0] z0, zmid);",
        f"  logic [{max_bit}:0] m;",
        "  always_comb begin",
        "    m = a;",
    ]
    if is_ring:
        for i in range(n):
            src = ((i - 1) % n) * 4
            dst = i * 4
            lines.append(f"    if (b[{i}]) m[{dst} +: 5] = m[{src} +: 5] ^ c;")
    else:
        for i in range(1, n):
            src = (i - 1) * 4
            dst = i * 4
            lines.append(f"    if (b[{i}]) m[{dst} +: 5] = m[{src} +: 5] ^ c;")
    lines.append("  end")
    lines.append(f"  assign z0 = m[{(n - 1) * 4} +: 5];")
    lines.append(f"  assign zmid = m[{(n // 2) * 4} +: 5];")
    lines.append("endmodule")
    return "\n".join(lines) + "\n"


class TestPR2ReviewRound28(unittest.TestCase):
    def test_01_keep87_single_process_import_order(self):
        env = os.environ.copy()
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        code_pair = (
            "import unittest, test_pr2_review_round27, test_architecture_gates; "
            "r = unittest.TextTestRunner(verbosity=2).run("
            "unittest.defaultTestLoader.loadTestsFromName("
            "'test_architecture_gates.ArchitectureGatesTest.test_03_central_state_registry_coverage_and_cross_writes')); "
            "raise SystemExit(0 if r.wasSuccessful() else 1)"
        )
        p1 = subprocess.run([sys.executable, "-B", "-c", code_pair], cwd=TESTS, env=env, capture_output=True, text=True)
        self.assertEqual(p1.returncode, 0, p1.stdout + p1.stderr)

        code_all = (
            "import importlib, unittest, run_all_gates; "
            "[importlib.import_module(m) for m in run_all_gates.MODULES]; "
            "r = unittest.TextTestRunner(verbosity=2).run("
            "unittest.defaultTestLoader.loadTestsFromName("
            "'test_architecture_gates.ArchitectureGatesTest.test_03_central_state_registry_coverage_and_cross_writes')); "
            "raise SystemExit(0 if r.wasSuccessful() else 1)"
        )
        p2 = subprocess.run([sys.executable, "-B", "-c", code_all], cwd=TESTS, env=env, capture_output=True, text=True)
        self.assertEqual(p2.returncode, 0, p2.stdout + p2.stderr)

    def test_02_keep88_strided_part_select_chains(self):
        pf, df, _ = r27._run_sv_json(SV_K88)
        pm, dm, _ = r27._run_sv_json(SV_K88_MINUS)
        pr, dr, _ = r27._run_sv_json(_rev_always_comb(SV_K88, 4, 12))
        for p in (pf, pm, pr):
            self.assertEqual(p.returncode, 0, p.stderr)
        ef, em, er = r27._ep_comb(df), r27._ep_comb(dm), r27._ep_comb(dr)
        self.assertGreaterEqual(ef["top.z1"], 44.0)
        self.assertAlmostEqual(ef["top.z2"], 50.0, places=4)
        self.assertAlmostEqual(em["top.z1"], ef["top.z1"], places=4)
        self.assertAlmostEqual(em["top.z2"], ef["top.z2"], places=4)
        self.assertAlmostEqual(er["top.z1"], ef["top.z1"], places=4)
        self.assertAlmostEqual(er["top.z2"], ef["top.z2"], places=4)

        # Strided +: and -: sweep across 7..13 cells (including (11,3) and (12,5) top.z0).
        sweep = [
            (7, 2), (7, 3), (8, 3), (9, 2), (9, 4), (10, 3),
            (11, 2), (11, 3), (11, 4), (12, 5), (13, 2), (13, 3), (13, 4),
        ]
        for n, stride in sweep:
            p_pos, d_pos, _ = r27._run_sv_json(_gen_strided_all_out(n, stride, use_minus=False))
            p_neg, d_neg, _ = r27._run_sv_json(_gen_strided_all_out(n, stride, use_minus=True))
            p_shf, d_shf, _ = r27._run_sv_json(_gen_strided_all_out(n, stride, use_minus=False, seed=42 + n * 10 + stride))
            for p in (p_pos, p_neg, p_shf):
                self.assertEqual(p.returncode, 0, (n, stride, p.stderr))
            ep_p, ep_n, ep_s = r27._ep_comb(d_pos), r27._ep_comb(d_neg), r27._ep_comb(d_shf)
            for i in range(n):
                zk = f"top.z{i}"
                self.assertAlmostEqual(ep_p[zk], ep_n[zk], places=4, msg=(n, stride, zk, "plus vs minus"))
                self.assertAlmostEqual(ep_p[zk], ep_s[zk], places=4, msg=(n, stride, zk, "fwd vs shuf"))
            if (n, stride) == (11, 3):
                self.assertGreaterEqual(ep_p["top.z0"], 55.0)
            if (n, stride) == (12, 5):
                self.assertGreaterEqual(ep_p["top.z0"], 58.3)

        # 9-cell stride-2 and 20-cell stride-3 chains.
        p9, d9, _ = r27._run_sv_json(_gen_strided_chain(9, 2, ("^", "+")))
        p20_add, d20_add, _ = r27._run_sv_json(_gen_strided_chain(20, 3, ("+",)))
        p20_xa, d20_xa, _ = r27._run_sv_json(_gen_strided_chain(20, 3, ("^", "+")))
        for p in (p9, p20_add, p20_xa):
            self.assertEqual(p.returncode, 0, p.stderr)
        self.assertGreaterEqual(r27._ep_comb(d9)["top.z1"], 44.0)
        self.assertAlmostEqual(r27._ep_comb(d20_add)["top.z1"], 146.3, places=4)
        self.assertGreaterEqual(r27._ep_comb(d20_xa)["top.z1"], 102.3)

        # Preserve KEEP-82r flat DAG and true ring values.
        pk82, dk82, _ = r27._run_sv_json(r27.SV_K82R_1D)
        prng, drng, _ = r27._run_sv_json(r27.SV_TRUE_RING)
        self.assertEqual(pk82.returncode, 0, pk82.stderr)
        self.assertEqual(prng.returncode, 0, prng.stderr)
        self.assertAlmostEqual(r27._ep_comb(dk82)["top.z0"], 32.0, places=4)
        self.assertAlmostEqual(r27._ep_comb(drng)["top.z0"], 48.0, places=4)

    def test_03_keep89_chain_feeding_ring(self):
        pf, df, _ = r27._run_sv_json(SV_K89)
        pr, dr, _ = r27._run_sv_json(_rev_always_comb(SV_K89, 4, 16))
        self.assertEqual(pf.returncode, 0, pf.stderr)
        self.assertEqual(pr.returncode, 0, pr.stderr)
        ef, er = r27._ep_comb(df), r27._ep_comb(dr)
        self.assertAlmostEqual(ef["top.z1"], 41.3, places=4)
        self.assertGreaterEqual(ef["top.z0"], 32.1)
        self.assertGreaterEqual(ef["top.y"], 33.7)
        for k in ("top.z0", "top.z1", "top.y"):
            self.assertAlmostEqual(ef[k], er[k], places=4, msg=(k, "fwd vs rev"))

        expected = {7: (38.0, 42.5), 8: (39.6, 44.1), 12: (54.8, 59.3), 20: (85.2, 89.7)}
        for rl, (exp_ch, exp_ih) in expected.items():
            p_f, d_f, _ = r27._run_sv_json(_gen_chain_to_ring(rl, 4, rev=False))
            p_r, d_r, _ = r27._run_sv_json(_gen_chain_to_ring(rl, 4, rev=True))
            p_i, d_i, _ = r27._run_sv_json(_gen_chain_to_ring(rl, 4, rev=False, inline_heavy=True))
            for p in (p_f, p_r, p_i):
                self.assertEqual(p.returncode, 0, (rl, p.stderr))
            self.assertAlmostEqual(r27._ep_comb(d_f)["top.z_end"], exp_ch, places=4)
            self.assertAlmostEqual(r27._ep_comb(d_r)["top.z_end"], exp_ch, places=4)
            self.assertAlmostEqual(r27._ep_comb(d_i)["top.z_end"], exp_ih, places=4)

        pmf, dmf, _ = r27._run_sv_json(_gen_mixed_wire_ring(rev=False))
        pmr, dmr, _ = r27._run_sv_json(_gen_mixed_wire_ring(rev=True))
        self.assertEqual(pmf.returncode, 0, pmf.stderr)
        self.assertEqual(pmr.returncode, 0, pmr.stderr)
        em_f, em_r = r27._ep_comb(dmf)["top.z_end"], r27._ep_comb(dmr)["top.z_end"]
        self.assertGreaterEqual(em_f, 32.0)
        self.assertAlmostEqual(em_f, em_r, places=4)

        phf, dhf, _ = r27._run_sv_json(_gen_hub_multiplier_ring(rev=False))
        phr, dhr, _ = r27._run_sv_json(_gen_hub_multiplier_ring(rev=True))
        self.assertEqual(phf.returncode, 0, phf.stderr)
        self.assertEqual(phr.returncode, 0, phr.stderr)
        eh_f, eh_r = r27._ep_comb(dhf), r27._ep_comb(dhr)
        self.assertGreaterEqual(eh_f["top.z0"], 20.0)
        for k in ("top.z0", "top.z_hub"):
            self.assertAlmostEqual(eh_f[k], eh_r[k], places=4, msg=(k, "hub fwd vs rev"))

    def test_04_perf_cache_workers_parity(self):
        pr, dr, dt_r = r27._run_sv_json(_gen_big_ps(128, True))
        pc, dc, dt_c = r27._run_sv_json(_gen_big_ps(128, False))
        self.assertEqual(pr.returncode, 0, pr.stderr)
        self.assertEqual(pc.returncode, 0, pc.stderr)
        self.assertLess(dt_r, 15.0, f"128-node +: ring took {dt_r:.2f}s")
        self.assertLess(dt_c, 15.0, f"128-node +: chain took {dt_c:.2f}s")
        self.assertGreaterEqual(r27._ep_comb(dr)["top.z0"], 200.0)
        self.assertGreaterEqual(r27._ep_comb(dc)["top.z0"], 400.0)

        for name, sv, exp_y0 in (
            ("dag8", r27._gen_k86_dag(8, True), 12.0),
            ("1jj8", r27._gen_k86_1jj(8, True), 72.6),
            ("dyn8", r27._gen_k86_dyn_jj(8, True), 12.0),
        ):
            p, d, dt = r27._run_sv_json(sv)
            self.assertEqual(p.returncode, 0, (name, p.stderr))
            self.assertLess(dt, 10.0, f"{name} took {dt:.2f}s")
            self.assertAlmostEqual(r27._ep_comb(d)["top.y0"], exp_y0, places=4, msg=name)

        for name, sv in (("k88", SV_K88), ("k89", SV_K89)):
            p1, d1, _ = r27._run_sv_json(sv)
            pw, dw, _ = r27._run_sv_json(sv, extra_args=("--workers", "2"))
            (pc1, dc1), (pc2, dc2) = r27._run_sv_cache(sv)
            self.assertEqual(p1.returncode, 0, (name, "base", p1.stderr))
            self.assertEqual(pw.returncode, 0, (name, "workers", pw.stderr))
            self.assertEqual(pc1.returncode, 0, (name, "cache1", pc1.stderr))
            self.assertEqual(pc2.returncode, 0, (name, "cache2", pc2.stderr))
            base_ep = r27._ep_comb(d1)
            self.assertEqual(base_ep, r27._ep_comb(dw), f"{name} workers mismatch")
            self.assertEqual(base_ep, r27._ep_comb(dc1), f"{name} cache1 mismatch")
            self.assertEqual(base_ep, r27._ep_comb(dc2), f"{name} cache2 mismatch")


if __name__ == "__main__":
    unittest.main()
