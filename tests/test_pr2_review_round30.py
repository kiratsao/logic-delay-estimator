#!/usr/bin/env python3
"""PR #2 Round 30 review regression suite (KEEP-94, KEEP-95, KEEP-91r, KEEP-96, NOTE-185, NOTE-186)."""

import os
import sys
import unittest

TESTS = os.path.dirname(os.path.abspath(__file__))
if TESTS not in sys.path:
    sys.path.insert(0, TESTS)

import test_pr2_review_round27 as r27


def _make_tlb_packed(n):
    w = (n - 1).bit_length()
    return f"""\
typedef struct packed {{logic [0:0] vld; logic [0:0] h; logic [5:0] tag; logic [0:0] lru;}} e_t;
module top(input logic clk, input logic rq, input logic [5:0] k, output logic hit, multi, output logic [{w - 1}:0] hi);
  e_t [{n - 1}:0] q_e, n_e;
  logic seen, fv;
  logic [{w - 1}:0] vi;
  always_comb begin
    n_e = q_e;
    for (int i = 0; i < {n}; i++) n_e[i].h = n_e[i].vld && n_e[i].tag == k;
    multi = 1'b0; seen = 1'b0;
    for (int i = 0; i < {n}; i++) begin if (n_e[i].h && seen) multi = 1'b1; if (n_e[i].h) seen = 1'b1; end
    if (multi) for (int i = 0; i < {n}; i++) if (n_e[i].h) n_e[i].vld = 1'b0;
    hit = seen && !multi; hi = '0;
    for (int i = 0; i < {n}; i++) if (n_e[i].h) hi = i[{w - 1}:0];
    fv = 1'b0; vi = '0;
    for (int i = {n - 1}; i >= 0; i--) if (!n_e[i].vld) begin fv = 1'b1; vi = i[{w - 1}:0]; end
    if (!fv) for (int i = {n - 1}; i >= 0; i--) if (!n_e[i].lru) vi = i[{w - 1}:0];
    if (rq && !hit) n_e[vi] = {{1'b1, 1'b0, k, 1'b1}};
    else if (rq) n_e[hi].lru = 1'b1;
  end
  always_ff @(posedge clk) q_e <= n_e;
endmodule
"""


def _make_tlb_flat(n):
    w = (n - 1).bit_length()
    return f"""\
module top(input logic clk, input logic rq, input logic [5:0] k, output logic hit, multi, output logic [{w - 1}:0] hi);
  logic [{n - 1}:0] q_vld, n_vld, q_lru, n_lru, h;
  logic [5:0] q_tag [{n - 1}:0], n_tag [{n - 1}:0];
  logic seen, fv;
  logic [{w - 1}:0] vi;
  always_comb begin
    n_vld = q_vld; n_lru = q_lru;
    for (int i = 0; i < {n}; i++) n_tag[i] = q_tag[i];
    for (int i = 0; i < {n}; i++) h[i] = n_vld[i] && n_tag[i] == k;
    multi = 1'b0; seen = 1'b0;
    for (int i = 0; i < {n}; i++) begin if (h[i] && seen) multi = 1'b1; if (h[i]) seen = 1'b1; end
    if (multi) for (int i = 0; i < {n}; i++) if (h[i]) n_vld[i] = 1'b0;
    hit = seen && !multi; hi = '0;
    for (int i = 0; i < {n}; i++) if (h[i]) hi = i[{w - 1}:0];
    fv = 1'b0; vi = '0;
    for (int i = {n - 1}; i >= 0; i--) if (!n_vld[i]) begin fv = 1'b1; vi = i[{w - 1}:0]; end
    if (!fv) for (int i = {n - 1}; i >= 0; i--) if (!n_lru[i]) vi = i[{w - 1}:0];
    if (rq && !hit) begin n_vld[vi] = 1'b1; n_tag[vi] = k; n_lru[vi] = 1'b1; end
    else if (rq) n_lru[hi] = 1'b1;
  end
  always_ff @(posedge clk) begin q_vld <= n_vld; q_lru <= n_lru; for (int i = 0; i < {n}; i++) q_tag[i] <= n_tag[i]; end
endmodule
"""


def _make_sbuf_unpacked(n):
    w = (n - 1).bit_length()
    return f"""\
typedef struct {{logic vld; logic cmt; logic [5:0] addr; logic [7:0] data;}} sb_e_t;
module top(input logic clk, input logic enq, input logic fl, input logic ret, input logic [{w - 1}:0] ai, input logic [5:0] qaddr, input logic [7:0] wdata, output logic mhit, output logic [7:0] mdata);
  sb_e_t q_e [{n - 1}:0];
  sb_e_t n_e [{n - 1}:0];
  logic [{w - 1}:0] ri;
  logic rv;
  always_comb begin
    for (int i = 0; i < {n}; i++) n_e[i] = q_e[i];
    if (fl) for (int i = 0; i < {n}; i++) if (!n_e[i].cmt) n_e[i].vld = 1'b0;
    rv = 1'b0; ri = '0;
    for (int i = {n - 1}; i >= 0; i--) if (n_e[i].vld && n_e[i].cmt) begin rv = 1'b1; ri = i[{w - 1}:0]; end
    if (ret && rv) n_e[ri].vld = 1'b0;
    if (enq) begin n_e[ai].vld = 1'b1; n_e[ai].cmt = 1'b0; n_e[ai].addr = qaddr; n_e[ai].data = wdata; end
    mhit = 1'b0; mdata = '0;
    for (int i = 0; i < {n}; i++) if (n_e[i].vld && n_e[i].addr == qaddr) begin mhit = 1'b1; mdata = n_e[i].data; end
  end
  always_ff @(posedge clk) for (int i = 0; i < {n}; i++) q_e[i] <= n_e[i];
endmodule
"""


def _make_iq(n, with_alloc=True):
    w = (n - 1).bit_length()
    alloc_stmt = (
        "if (enq) begin n_e[ai].vld = 1'b1; n_e[ai].rdy = enq_rdy; n_e[ai].tag = enq_tag; end\n"
        if with_alloc else ""
    )
    return f"""\
typedef struct packed {{logic [0:0] vld; logic [0:0] rdy; logic [3:0] tag;}} e_t;
module top(input logic clk, input logic enq, enq_rdy, input logic [3:0] enq_tag, input logic [{w - 1}:0] ai, input logic wk_v, input logic [3:0] wk_tag, output logic gv, output logic [{w - 1}:0] gi);
  e_t [{n - 1}:0] q_e, n_e;
  always_comb begin
    n_e = q_e;
    for (int i = 0; i < {n}; i++) if (n_e[i].vld && wk_v && n_e[i].tag == wk_tag) n_e[i].rdy = 1'b1;
    {alloc_stmt}    gv = 1'b0; gi = '0;
    for (int i = {n - 1}; i >= 0; i--) if (n_e[i].vld && n_e[i].rdy) begin gv = 1'b1; gi = i[{w - 1}:0]; end
    for (int i = 0; i < {n}; i++) if (gv && gi == i[{w - 1}:0]) n_e[i].vld = 1'b0;
  end
  always_ff @(posedge clk) q_e <= n_e;
endmodule
"""


def _make_k91_sweep(width, stride, count, wire_ctrl=False):
    row_w = stride * count + width + 4
    c_w = max(width * count, 8)
    outs = ", ".join(f"z{i}" for i in range(count))
    lines = [
        f"module top(input logic [{row_w - 1}:0] a, input logic [{c_w - 1}:0] c, output logic [{width - 1}:0] {outs});",
    ]
    if wire_ctrl:
        lines.append(f"  logic [{width - 1}:0] w [0:{count - 1}];")
        lines.append("  always_comb begin")
        for i in range(count):
            src = f"a[0 +: {width}]" if i == 0 else f"w[{i - 1}]"
            lines.append(f"    w[{i}] = {src} + c[{i * width} +: {width}];")
        lines.append("  end")
        for i in range(count):
            lines.append(f"  assign z{i} = w[{i}];")
    else:
        lines.append(f"  logic [1:0][{row_w - 1}:0] m;")
        lines.append("  always_comb begin")
        lines.append("    m[0] = a; m[1] = a;")
        for i in range(count):
            dst_lo = (i + 1) * stride
            src_lo = i * stride
            lines.append(f"    m[1][{dst_lo} +: {width}] = m[1][{src_lo} +: {width}] + c[{i * width} +: {width}];")
        lines.append("  end")
        for i in range(count):
            lines.append(f"  assign z{i} = m[1][{(i + 1) * stride} +: {width}];")
    lines.append("endmodule")
    return "\n".join(lines) + "\n"


SV_K95 = """\
module top(input logic clk, input logic [31:0] a, input logic [31:0] b, c, d, e, input logic [1:0] idx, input logic [2:0] jj, input logic [7:0] q [0:15], output logic [4:0] z2);
  logic [3:0][7:0] m;
  logic [7:0] t [0:3];
  always_comb begin
    m[0] = q[0]; m[1] = q[1]; m[2] = q[2]; m[3] = q[3];
    t[0] = q[8]; t[1] = q[9]; t[2] = q[10]; t[3] = q[11];
    t[idx][7:3] = (t[jj[1:0]][3 +: 5] + m[jj[1:0]][7 -: 5]);
    if (b[1]) t[2][7:3] = (t[idx][7:3] + m[idx][4:0]);
    if (b[2]) m[1][7 -: 5] = (t[2][7:3] + t[2][4 -: 5]);
    t[2] = m[idx] + c[5 +: 8];
    if (b[6]) t[jj[1:0]][7 -: 5] = t[2][4 -: 5] + c[6 +: 5];
  end
  assign z2 = t[2][7:3];
endmodule
"""

SV_N186 = """\
module top(input logic [7:0] q [0:3], input logic [3:0] b, input logic [4:0] c, input logic [1:0] idx, input logic [2:0] jj, output logic [7:0] y1);
  logic [3:0][7:0] m;
  always_comb begin
    for (int i = 0; i < 4; i++) m[i] = q[i];
    if (b[0]) m[0][7:3] = m[3][4:0] + c;
    m[1][7:3] = m[idx][4:0] + c;
    m[jj[1:0]][4:0] = m[1][7:3] + c;
  end
  assign y1 = m[1];
endmodule
"""

SV_K91A_PS = """\
module top(input logic [15:0] a, input logic [31:0] c, output logic [4:0] z1, z2, z3);
  logic [1:0][15:0] m;
  always_comb begin
    m[0] = a; m[1] = a;
    m[1][2 +: 5] = m[1][0 +: 5] + c[0 +: 5];
    m[1][4 +: 5] = m[1][2 +: 5] + c[5 +: 5];
    m[1][6 +: 5] = m[1][4 +: 5] + c[10 +: 5];
  end
  assign z1 = m[1][2 +: 5];
  assign z2 = m[1][4 +: 5];
  assign z3 = m[1][6 +: 5];
endmodule
"""

SV_K91A_COL = """\
module top(input logic [15:0] a, input logic [31:0] c, output logic [4:0] z1, z2, z3);
  logic [1:0][15:0] m;
  always_comb begin
    m[0] = a; m[1] = a;
    m[1][6:2] = m[1][4:0] + c[4:0];
    m[1][8:4] = m[1][6:2] + c[9:5];
    m[1][10:6] = m[1][8:4] + c[14:10];
  end
  assign z1 = m[1][6:2];
  assign z2 = m[1][8:4];
  assign z3 = m[1][10:6];
endmodule
"""

SV_K91B = """\
module top(input logic [15:0] a, input logic [4:0] c, d, output logic [4:0] z1, z2);
  logic [1:0][15:0] m;
  always_comb begin
    m[0] = a; m[1] = a;
    m[1][6 +: 5] = m[1][3 +: 5] + d;
    m[1][9 +: 5] = m[1][9 +: 5] + c;
  end
  assign z1 = m[1][6 +: 5];
  assign z2 = m[1][9 +: 5];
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

SV_K91_XROW = """\
module top(input logic [15:0] a, input logic [31:0] c, output logic [4:0] z1, z2, z3, z4);
  logic [1:0][15:0] m;
  always_comb begin
    m[0] = a; m[1] = a;
    m[1][2 +: 5] = m[0][0 +: 5] + c[0 +: 5];
    m[0][4 +: 5] = m[1][2 +: 5] + c[5 +: 5];
    m[1][4 +: 5] = m[0][4 +: 5] + c[10 +: 5];
    m[0][6 +: 5] = m[1][4 +: 5] + c[15 +: 5];
  end
  assign z1 = m[1][2 +: 5];
  assign z2 = m[0][4 +: 5];
  assign z3 = m[1][4 +: 5];
  assign z4 = m[0][6 +: 5];
endmodule
"""

SV_K91_REWRITTEN = """\
module top(input logic [15:0] a, input logic [31:0] c, output logic [4:0] z1, z2);
  logic [1:0][15:0] m;
  always_comb begin
    m[0] = a; m[1] = a;
    m[1][2 +: 5] = m[1][0 +: 5] + c[0 +: 5];
    m[1][2 +: 5] = m[1][2 +: 5] ^ c[5 +: 5];
    m[1][4 +: 5] = m[1][2 +: 5] + c[10 +: 5];
  end
  assign z1 = m[1][2 +: 5];
  assign z2 = m[1][4 +: 5];
endmodule
"""

SV_K96_C2_PE = """\
typedef struct packed {logic [7:0] f; logic [7:0] g;} s_t;
module top(input logic b0, b1, b2, input logic [7:0] c, input logic [1:0] idx, input s_t [3:0] q, output logic [7:0] yd);
  s_t [3:0] m;
  always_comb begin
    for (int i = 0; i < 4; i++) begin m[i].f = q[i].f; m[i].g = q[i].g; end
    if (b0) m[2].f = m[0].f + c;
    if (b1) m[2].f = m[2].f + c;
    if (b2) m[2].f[7:3] = m[0].f[4:0] + c[4:0];
  end
  assign yd = m[idx].f;
endmodule
"""

SV_K96_C2_WA = SV_K96_C2_PE.replace(
    "for (int i = 0; i < 4; i++) begin m[i].f = q[i].f; m[i].g = q[i].g; end",
    "m = q;",
)

SV_K96_C2_3B = SV_K96_C2_WA.replace(
    "if (b2) m[2].f[7:3] = m[0].f[4:0] + c[4:0];",
    "if (b2) m[2].f = m[2].f + c;",
)

SV_S9_COND = """\
typedef struct packed {logic [7:0] f; logic [7:0] g;} s_t;
module top(input logic [15:0] b, input logic [7:0] c, input logic [1:0] idx, input logic [2:0] jj, input s_t [3:0] q, output logic [7:0] y);
  s_t [3:0] m;
  always_comb begin
    m = q;
    if (b[0]) m[idx].f = m[jj[1:0]].g + c;
    if (b[1]) m[jj[1:0]].g = m[idx].f ^ c;
    if (b[2]) m[0].f = m[idx].g + c;
    if (b[3]) m[1].g = m[jj[1:0]].f ^ c;
    if (b[4]) m[2].f = m[1].g + c;
    if (b[5]) m[3].g = m[2].f ^ c;
    if (b[6]) m[idx].g = m[3].g + c;
    if (b[7]) m[jj[1:0]].f = m[0].f ^ c;
    if (b[8]) m[0].g = m[idx].f + m[jj[1:0]].g;
  end
  assign y = m[idx].f;
endmodule
"""

SV_STRUCT4_12 = """\
typedef struct packed {logic [7:0] f; logic [7:0] g;} s_t;
module top(input logic [15:0] b, input logic [7:0] c, input logic [1:0] idx, input logic [2:0] jj, input s_t [3:0] q, output logic [7:0] y0, y1);
  s_t [3:0] m;
  always_comb begin
    m = q;
    if (b[0]) m[idx].f = m[jj[1:0]].g + c;
    if (b[1]) m[jj[1:0]].g = m[idx].f ^ c;
    if (b[2]) m[0].f = m[idx].g + c;
    if (b[3]) m[1].g = m[jj[1:0]].f ^ c;
    if (b[4]) m[2].f = m[1].g + c;
    if (b[5]) m[3].g = m[2].f ^ c;
    if (b[6]) m[idx].g = m[3].g + c;
    if (b[7]) m[jj[1:0]].f = m[0].f ^ c;
    if (b[8]) m[0].g = m[idx].f + m[jj[1:0]].g;
    if (b[9]) m[1].f = m[2].g + c;
    if (b[10]) m[2].g = m[3].f ^ c;
    if (b[11]) m[3].f = m[idx].f + c;
  end
  assign y0 = m[idx].f;
  assign y1 = m[jj[1:0]].g;
endmodule
"""


class TestPR2ReviewRound30(unittest.TestCase):
    def test_01_keep94_tlb_and_realistic_queues_cpu(self):
        p16, d16, dt16 = r27._run_sv_json(_make_tlb_packed(16), timeout_s=20)
        self.assertEqual(p16.returncode, 0, p16.stderr)
        self.assertLess(dt16, 4.5, f"TLB16 took {dt16:.2f}s")
        e16 = r27._ep_comb(d16)
        self.assertAlmostEqual(e16["top.hit"], 20.6, places=4)
        self.assertAlmostEqual(e16["top.hi"], 46.8, places=4)
        self.assertAlmostEqual(e16["top.multi"], 18.6, places=4)

        p32, d32, dt32 = r27._run_sv_json(_make_tlb_packed(32), timeout_s=25)
        self.assertEqual(p32.returncode, 0, p32.stderr)
        self.assertLess(dt32, 8.0, f"TLB32 took {dt32:.2f}s")
        e32 = r27._ep_comb(d32)
        self.assertAlmostEqual(e32["top.hit"], 23.6, places=4)
        self.assertAlmostEqual(e32["top.hi"], 77.0, places=4)
        self.assertAlmostEqual(e32["top.multi"], 21.6, places=4)

        pf16, df16, dtf16 = r27._run_sv_json(_make_tlb_flat(16), timeout_s=20)
        self.assertEqual(pf16.returncode, 0, pf16.stderr)
        self.assertLess(dtf16, 4.5, f"TLB_FL_16 took {dtf16:.2f}s")
        ef16 = r27._ep_comb(df16)
        self.assertAlmostEqual(ef16["top.hit"], e16["top.hit"], places=4)
        self.assertAlmostEqual(ef16["top.hi"], e16["top.hi"], places=4)
        self.assertAlmostEqual(ef16["top.multi"], e16["top.multi"], places=4)

        psb, dsb, dtsb = r27._run_sv_json(_make_sbuf_unpacked(16), timeout_s=20)
        self.assertEqual(psb.returncode, 0, psb.stderr)
        self.assertLess(dtsb, 6.0, f"C4_sbuf_su_n16 took {dtsb:.2f}s")
        esb = r27._ep_comb(dsb)
        self.assertAlmostEqual(esb["top.mdata"], 32.8, places=4)
        self.assertAlmostEqual(esb["top.mhit"], 11.6, places=4)
        self.assertAlmostEqual(esb["top.ri"], 29.2, places=4)

    def test_02_keep95_and_note186_sym_alias_and_q_expand(self):
        p95, d95, _ = r27._run_sv_json(SV_K95)
        self.assertEqual(p95.returncode, 0, p95.stderr)
        z2 = r27._ep_comb(d95)["top.z2"]
        self.assertGreaterEqual(z2, 41.9)
        self.assertAlmostEqual(z2, 45.3, places=4)

        p186, d186, _ = r27._run_sv_json(SV_N186)
        self.assertEqual(p186.returncode, 0, p186.stderr)
        e186 = r27._ep_comb(d186)
        self.assertIn("top.y1", e186)
        self.assertAlmostEqual(e186["top.y1"], 24.8, places=4)

    def test_03_note185_linear_iq_scaling(self):
        expected_gv = {4: 23.0, 8: 33.3, 16: 48.4, 32: 79.1, 64: 135.0}
        prev_gv = 0.0
        for n in (4, 8, 16, 32, 64):
            p, d, dt = r27._run_sv_json(_make_iq(n, with_alloc=True), timeout_s=25)
            self.assertEqual(p.returncode, 0, (n, p.stderr))
            gv = r27._ep_comb(d)["top.gv"]
            self.assertAlmostEqual(gv, expected_gv[n], places=4, msg=f"N={n}")
            self.assertGreater(gv, prev_gv)
            prev_gv = gv
            if n == 64:
                self.assertLess(gv, 160.0)
                self.assertLess(dt, 8.0, f"N185_64_al took {dt:.2f}s")

        pna, dna, dtna = r27._run_sv_json(_make_iq(64, with_alloc=False), timeout_s=25)
        self.assertEqual(pna.returncode, 0, pna.stderr)
        self.assertLess(dtna, 8.0, f"N185_64_na took {dtna:.2f}s")
        self.assertAlmostEqual(r27._ep_comb(dna)["top.gv"], 135.0, places=4)

    def test_04_keep91_residual_three_slices_and_self_read(self):
        for label, sv in (("ps", SV_K91A_PS), ("col", SV_K91A_COL)):
            p, d, _ = r27._run_sv_json(sv)
            self.assertEqual(p.returncode, 0, (label, p.stderr))
            ep = r27._ep_comb(d)
            for k in ("top.z1", "top.z2", "top.z3"):
                self.assertAlmostEqual(ep[k], 18.0, places=4, msg=(label, k))

        pb, db, _ = r27._run_sv_json(SV_K91B)
        self.assertEqual(pb.returncode, 0, pb.stderr)
        eb = r27._ep_comb(db)
        self.assertAlmostEqual(eb["top.z1"], 12.0, places=4)
        self.assertAlmostEqual(eb["top.z2"], 12.0, places=4)

        p2c, d2c, _ = r27._run_sv_json(SV_K91_2CYC)
        self.assertEqual(p2c.returncode, 0, p2c.stderr)
        self.assertAlmostEqual(r27._ep_comb(d2c)["top.z"], 7.6, places=4)

        px, dx, _ = r27._run_sv_json(SV_K91_XROW)
        self.assertEqual(px.returncode, 0, px.stderr)
        ex = r27._ep_comb(dx)
        self.assertGreaterEqual(ex["top.z1"], 6.0)
        self.assertAlmostEqual(ex["top.z1"], 18.0, places=4)
        self.assertGreaterEqual(ex["top.z2"], 12.0)
        self.assertAlmostEqual(ex["top.z2"], 24.0, places=4)
        self.assertAlmostEqual(ex["top.z3"], 18.0, places=4)
        self.assertAlmostEqual(ex["top.z4"], 24.0, places=4)

        prw, drw, _ = r27._run_sv_json(SV_K91_REWRITTEN)
        self.assertEqual(prw.returncode, 0, prw.stderr)
        erw = r27._ep_comb(drw)
        self.assertGreaterEqual(erw["top.z1"], 13.7)
        self.assertAlmostEqual(erw["top.z1"], 15.3, places=4)
        self.assertAlmostEqual(erw["top.z2"], 15.3, places=4)

        for width, stride, count in ((5, 2, 3), (5, 2, 5), (5, 3, 5)):
            ps, ds, _ = r27._run_sv_json(_make_k91_sweep(width, stride, count, wire_ctrl=False))
            pw, dw, _ = r27._run_sv_json(_make_k91_sweep(width, stride, count, wire_ctrl=True))
            self.assertEqual(ps.returncode, 0, ((width, stride, count), ps.stderr))
            self.assertEqual(pw.returncode, 0, ((width, stride, count), pw.stderr))
            eps, epw = r27._ep_comb(ds), r27._ep_comb(dw)
            for i in range(count):
                k = f"top.z{i}"
                self.assertGreaterEqual(eps[k], epw[k], msg=(width, stride, count, k))
            last_k = f"top.z{count - 1}"
            self.assertAlmostEqual(eps[last_k], epw[last_k], places=4, msg=(width, stride, count, last_k))

    def test_05_keep96_c2_seq_chain_and_c3a_small_struct_array(self):
        for label, sv, exp_yd in (
            ("k96_c2_pe", SV_K96_C2_PE, 18.8),
            ("k96_c2_wa", SV_K96_C2_WA, 17.1),
            ("k96_c2_3b", SV_K96_C2_3B, 24.8),
        ):
            p, d, dt = r27._run_sv_json(sv)
            self.assertEqual(p.returncode, 0, (label, p.stderr))
            self.assertLess(dt, 4.0, f"{label} took {dt:.2f}s")
            self.assertAlmostEqual(r27._ep_comb(d)["top.yd"], exp_yd, places=4, msg=label)

        for label, sv, exp_map in (
            ("s9_cond", SV_S9_COND, {"top.y": 56.8}),
            ("struct4_12", SV_STRUCT4_12, {"top.y0": 73.8, "top.y1": 73.8}),
        ):
            p, d, dt = r27._run_sv_json(sv, timeout_s=20)
            self.assertEqual(p.returncode, 0, (label, p.stderr))
            self.assertLess(dt, 4.0, f"{label} took {dt:.2f}s")
            ep = r27._ep_comb(d)
            for k, exp_v in exp_map.items():
                self.assertAlmostEqual(ep[k], exp_v, places=4, msg=(label, k))

    def test_06_cross_mode_invariance_and_m3_shadow(self):
        cases = (
            ("k95", SV_K95),
            ("n186", SV_N186),
            ("k91a", SV_K91A_PS),
            ("k91a_col", SV_K91A_COL),
            ("k91b", SV_K91B),
            ("k91_2cyc", SV_K91_2CYC),
            ("k91_xrow", SV_K91_XROW),
            ("k91_rewritten", SV_K91_REWRITTEN),
            ("k96_c2_pe", SV_K96_C2_PE),
            ("k96_c2_wa", SV_K96_C2_WA),
            ("k96_c2_3b", SV_K96_C2_3B),
            ("s9_cond", SV_S9_COND),
            ("struct4_12", SV_STRUCT4_12),
            ("sbuf_unpacked_16", _make_sbuf_unpacked(16)),
            ("n185_16_al", _make_iq(16, with_alloc=True)),
            ("tlb8", _make_tlb_packed(8)),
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
            # tlb8 without SCC hits pre-existing experimental col=AE sound=NO on HEAD; col=B is authoritative.
            check_ae = (name != "tlb8")
            bad_m3 = [
                ln for ln in m3_log.splitlines()
                if "M3-SHADOW" in ln and "status=" in ln and (
                    "reconcile=OK" not in ln
                    or ("col=B " in ln and "sound=yes" not in ln)
                    or (check_ae and "col=AE " in ln and "sound=yes" not in ln)
                )
            ]
            self.assertEqual(bad_m3, [], f"{name} bad M3-SHADOW lines: {bad_m3}")

        sv_k91a_rev = SV_K91A_PS.replace(
            "output logic [4:0] z1, z2, z3", "output logic [4:0] z3, z2, z1"
        ).replace(
            "  assign z1 = m[1][2 +: 5];\n  assign z2 = m[1][4 +: 5];\n  assign z3 = m[1][6 +: 5];",
            "  assign z3 = m[1][6 +: 5];\n  assign z2 = m[1][4 +: 5];\n  assign z1 = m[1][2 +: 5];",
        )
        sv_k91b_rev = SV_K91B.replace(
            "output logic [4:0] z1, z2", "output logic [4:0] z2, z1"
        ).replace(
            "  assign z1 = m[1][6 +: 5];\n  assign z2 = m[1][9 +: 5];",
            "  assign z2 = m[1][9 +: 5];\n  assign z1 = m[1][6 +: 5];",
        )
        for name, sv_f, sv_r in (("k91a", SV_K91A_PS, sv_k91a_rev), ("k91b", SV_K91B, sv_k91b_rev)):
            pf, df, _ = r27._run_sv_json(sv_f)
            pr, dr, _ = r27._run_sv_json(sv_r)
            self.assertEqual(pf.returncode, 0, (name, "fwd", pf.stderr))
            self.assertEqual(pr.returncode, 0, (name, "rev", pr.stderr))
            self.assertEqual(r27._ep_comb(df), r27._ep_comb(dr), f"{name} output-order mismatch")

    def test_07_verifier_r1_regressions(self):
        # Finding #1: shared-AST 2-slice self-read must track LHS in DepSet/dag_memo/M3-SHADOW.
        sv_f1 = """\
module top(input logic [7:0] q [0:3], input logic b0, b1, input logic [4:0] c, d, output logic [4:0] z1, z2);
  logic [3:0][7:0] m;
  always_comb begin
    for (int i = 0; i < 4; i++) m[i] = q[i];
    if (b0) m[1][4:0] = m[1][7:3] + c;
    if (b1) m[1][7:3] = m[1][7:3] + d;
  end
  assign z1 = m[1][4:0];
  assign z2 = m[1][7:3];
endmodule
"""
        sv_f1_rev = sv_f1.replace(
            "output logic [4:0] z1, z2", "output logic [4:0] z2, z1"
        ).replace(
            "  assign z1 = m[1][4:0];\n  assign z2 = m[1][7:3];",
            "  assign z2 = m[1][7:3];\n  assign z1 = m[1][4:0];",
        )
        p1, d1, _ = r27._run_sv_json(sv_f1)
        p0, d0, _ = r27._run_sv_json(sv_f1, env_extra={"LDE_O1_MEMO": "0"})
        pr, dr, _ = r27._run_sv_json(sv_f1_rev)
        pm, dm, _ = r27._run_sv_json(sv_f1, env_extra={"LDE_W27_AGREE": "1", "LDE_M3_SHADOW": "1"})
        for tag, proc in (("base", p1), ("o1=0", p0), ("rev", pr), ("m3", pm)):
            self.assertEqual(proc.returncode, 0, (tag, proc.stderr))
        ep1 = r27._ep_comb(d1)
        self.assertAlmostEqual(ep1["top.z1"], 24.8, places=4)
        self.assertAlmostEqual(ep1["top.z2"], 24.8, places=4)
        self.assertEqual(ep1, r27._ep_comb(d0), "Finding #1 O1=0 mismatch")
        self.assertEqual(ep1, r27._ep_comb(dr), "Finding #1 output-order mismatch")
        self.assertEqual(ep1, r27._ep_comb(dm), "Finding #1 W27+M3 mismatch")
        bad_f1_m3 = [
            ln for ln in (pm.stdout + "\n" + pm.stderr).splitlines()
            if "M3-SHADOW" in ln and "status=" in ln and ("reconcile=OK" not in ln or "sound=yes" not in ln)
        ]
        self.assertEqual(bad_f1_m3, [], f"Finding #1 bad M3-SHADOW lines: {bad_f1_m3}")

        # Finding #2: non-SCC same-prefix hub m[16] must match renamed w99.
        def _make_f2(ext_name):
            if ext_name.startswith("m["):
                decl = "  logic [16:0][7:0] m;\n"
                init = "    m = {q[15], q};\n"
            else:
                decl = "  logic [15:0][7:0] m;\n  logic [7:0] w99;\n"
                init = "    m = q;\n"
            terms = " ^ ".join(f"m[{i}]" for i in range(16))
            lines = [
                "module top(input logic [15:0] b, input logic [7:0] c, input logic [15:0][7:0] q, output logic [7:0] y);",
                decl.rstrip("\n"),
                "  always_comb begin",
                init.rstrip("\n"),
                f"    {ext_name} = ({terms}) + c;",
            ]
            for i in range(16):
                lines.append(f"    if (b[{i}]) m[{i}] = {ext_name} + c;")
            lines.append("  end\n  assign y = m[15];\nendmodule")
            return "\n".join(lines) + "\n"

        for ename in ("m[16]", "w99"):
            sv_f2 = _make_f2(ename)
            pb, db, _ = r27._run_sv_json(sv_f2, timeout_s=20)
            po, do, _ = r27._run_sv_json(sv_f2, env_extra={"LDE_O1_MEMO": "0"}, timeout_s=20)
            px, dx, _ = r27._run_sv_json(sv_f2, env_extra={"LDE_W27_AGREE": "1", "LDE_M3_SHADOW": "1"}, timeout_s=20)
            for tag, proc in (("base", pb), ("o1=0", po), ("m3", px)):
                self.assertEqual(proc.returncode, 0, (ename, tag, proc.stderr))
            epb = r27._ep_comb(db)
            self.assertAlmostEqual(epb["top.y"], 36.0, places=4, msg=ename)
            self.assertEqual(epb, r27._ep_comb(do), f"Finding #2 {ename} O1=0 mismatch")
            self.assertEqual(epb, r27._ep_comb(dx), f"Finding #2 {ename} W27+M3 mismatch")
            bad_f2_m3 = [
                ln for ln in (px.stdout + "\n" + px.stderr).splitlines()
                if "M3-SHADOW" in ln and "status=" in ln and (
                    "reconcile=OK" not in ln
                    or ("col=B " in ln and "sound=yes" not in ln)
                    or ("col=AE " in ln and "sound=yes" not in ln)
                )
            ]
            self.assertEqual(bad_f2_m3, [], f"Finding #2 {ename} bad M3-SHADOW lines: {bad_f2_m3}")

        # Findings #3 & #5: unit checks with lazy src imports.
        src_dir = os.path.join(os.path.dirname(TESTS), "src")
        if src_dir not in sys.path:
            sys.path.insert(0, src_dir)
        import delay_calc
        import fo4_state

        def _id(nm):
            return {"kind": "IdentifierName", "identifier": {"text": nm}}

        def _add(a, b):
            return {"kind": "BinaryExpression", "operatorToken": {"kind": "Op", "text": "+"}, "left": a, "right": b}

        def _mux(brs):
            return {"kind": "ArtificialMux", "branches": brs, "selects": [_id("top.sel")]}

        fo4_state.reset_global_state()
        try:
            gmap = {}
            for i in range(16):
                gmap[f"top.m[{i}].f"] = _mux([_add(_id(f"top.m[{(i + 1) % 16}].f"), _id(f"top.m[{(i + 2) % 16}].f"))])
            for i in range(7):
                nxt1 = f"top.z[{i + 1}]" if i < 6 else "top.m[idx].f"
                nxt2 = f"top.z[{(i + 2) % 7}]" if i < 5 else "top.m[idx].f"
                gmap[f"top.z[{i}]"] = _mux([_add(_id(nxt1), _id(nxt2))])
            gmap["top.m[idx].f"] = _mux([_add(_id("top.z[0]"), _id("top.z[1]"))])
            gmap["top.m[jj].f"] = _mux([_add(_id("top.m[0].f"), _id("top.m[1].f"))])
            for i in range(7, 16):
                gmap[f"top.z[{i}]"] = _mux([_add(_id("top.z[0]"), _id("top.z[1]"))])
            gmap["top.z[zz]"] = _mux([_add(_id("top.z[0]"), _id("top.z[1]"))])
            for k in gmap:
                fo4_state._OPTIONAL_WRITE_KEYS.add(k)
                fo4_state.index_array_sym_key(k)
                if "[" in k:
                    pfx = k[:k.find("[") + 1]
                    fo4_state._ARRAY_BASE_INDEX.setdefault(pfx, []).append(k)
            ctx = delay_calc.RunCtx(gmap, {}, delay_calc.DepSet(), {}, {}, services=delay_calc.ElabServices())
            smap, _, cbt, _, _ = delay_calc._opt_dense_scc_info(ctx)
            self.assertEqual(len(cbt), 2, cbt)
            tags = sorted(cbt)
            for i, ti in enumerate(tags):
                comp_i, mask_i = cbt[ti]
                for u in comp_i:
                    self.assertEqual(smap[u], ti, (ti, u))
                for tj in tags[i + 1:]:
                    self.assertEqual(comp_i & cbt[tj][0], frozenset(), (ti, tj))
            t_idx = smap["top.m[idx].f"]
            self.assertIn("top.m[idx].f", cbt[t_idx][0])
            self.assertNotIn("top.m[0].f", cbt[t_idx][0])
            self.assertNotIn("top.m[jj].f", smap)
            self.assertEqual(smap.get("top.z[zz]"), t_idx)
            self.assertIn("top.z[zz]", cbt[t_idx][0])
            self.assertEqual(cbt[t_idx][1].bit_count(), len(cbt[t_idx][0]))

            # Finding #5: nested _push_agg_self / _pop_agg_self discards/restores prev_sv[0].
            ctx5 = delay_calc.RunCtx({}, {}, delay_calc.DepSet(), {}, {}, services=delay_calc.ElabServices())
            sv1 = (1.0, [], frozenset(), frozenset(), None, 0, frozenset())
            sv2 = (2.0, [], frozenset(), frozenset(), None, 0, frozenset())
            fr1 = delay_calc._push_agg_self(ctx5, "top.m[0]", sv1, allow_reeval=False)
            tok1, st1 = fr1[2], fr1[5]
            self.assertIn(tok1, ctx5.current_path)
            self.assertEqual(ctx5.agg_self_state_tok, st1)
            fr2 = delay_calc._push_agg_self(ctx5, "top.m[0]", sv2, allow_reeval=False)
            tok2, st2 = fr2[2], fr2[5]
            self.assertNotIn(tok1, ctx5.current_path)
            self.assertNotIn(st1, ctx5.current_path)
            self.assertIn(tok2, ctx5.current_path)
            self.assertIn(st2, ctx5.current_path)
            delay_calc._pop_agg_self(ctx5, fr2)
            self.assertIn(tok1, ctx5.current_path)
            self.assertIn(st1, ctx5.current_path)
            self.assertNotIn(tok2, ctx5.current_path)
            self.assertNotIn(st2, ctx5.current_path)
            self.assertEqual(ctx5.agg_self_state_tok, st1)
            delay_calc._pop_agg_self(ctx5, fr1)
            self.assertNotIn(tok1, ctx5.current_path)
            self.assertNotIn(st1, ctx5.current_path)
            self.assertNotIn(("<agg-self-any>",), ctx5.current_path)
            self.assertIsNone(ctx5.agg_self_state_tok)
        finally:
            fo4_state.reset_global_state()


if __name__ == "__main__":
    unittest.main()
